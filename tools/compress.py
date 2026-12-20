"""Compress only the extension of an already replayed set.mm database.

Use the ProofScaffold revision in sources.json under "compression".
Re-parse the emitted text and compare every expanded label in stack order.
"""
import argparse
import json
import subprocess
import sys

from skfd.linker.emit.compressed import compress, compressed_lines
from skfd.proof._extraction import Layout, splice
from skfd.proof.slice import TheoremSlice
from skfd.verifier import mmverify

from check import BUILD, EVIDENCE, PIN, reference_check, require, sha


def encode(proof, mandatory, arity):
    names = list(dict.fromkeys(mandatory + proof))
    ids = {name: i for i, name in enumerate(names)}
    table, code = compress(
        [ids[k] for k in proof], [ids[k] for k in mandatory],
        {i: arity.get(k, 0) for k, i in ids.items()},
        lambda i: ("", names[i], "Label"),
    )
    lines = compressed_lines([names[i] for i in table], code)
    return ("\n" + "\n".join(lines) + "\n  ").encode("ascii")


def expand(body, mandatory, arity, limit):
    """A stack entry points to the start of its term in expanded RPN."""
    tokens = body.decode("ascii").split()
    end = tokens.index(")")
    require(tokens[0] == "(" and end + 1 < len(tokens), "expected compressed proof")
    names = mandatory + tokens[1:end]
    stack, saved, out = [], [], []
    ops = recalls = 0
    for op in mmverify.compressed_indices(tokens[end + 1:], len(names)):
        ops += 1
        if op is None:
            require(stack, "nothing to save")
            saved.append((stack[-1], len(out)))
        elif op >= len(names):
            start, stop = saved[op - len(names)]
            require(len(out) + stop - start <= limit, "recall exceeds source length")
            stack.append(len(out))
            out.extend(out[start:stop])
            recalls += 1
        else:
            label = names[op]
            n = arity.get(label, 0)
            require(n <= len(stack) and len(out) < limit, "invalid stack or length")
            if n:
                start = stack[-n]
                del stack[-n:]
            else:
                start = len(out)
            stack.append(start)
            out.append(label)
    require(stack == [0], "incomplete proof")
    return out, ops, len(saved), recalls


def pack(base, data, digest, labels):
    require(data.startswith(base) and sha(data) == digest, "wrong normal database")
    source = data[len(base):]
    original = Layout.scan(source).proofs
    require(set(original) == set(labels), "missing or unsupported source proof")
    contracts = {}
    for _ in TheoremSlice._scan(data, set(), digest, None, contracts, None):
        pass
    arity = {k: len(c.hypotheses) for k, c in contracts.items()}
    mandatory = {k: [h.label for h in contracts[k].hypotheses] for k in original}
    edits = []
    for k, span in original.items():
        require(not span.compressed, f"expected normal proof of {k}")
        steps = source[span.start:span.end].decode("ascii").split()
        edits.append((span.start, span.end, encode(steps, mandatory[k], arity)))
    result = splice(source, edits)
    emitted = Layout.scan(result).proofs
    require(list(original) == list(emitted), "label order changed")
    restore, rows = [], {}
    for k, span in emitted.items():
        old = original[k]
        old_body = source[old.start:old.end]
        new_body = result[span.start:span.end]
        steps = old_body.decode("ascii").split()
        out, ops, saves, recalls = expand(new_body, mandatory[k], arity, len(steps))
        require(out == steps, f"RPN mismatch in {k}")
        restore.append((span.start, span.end, old_body))
        rows[k] = dict(rpn_steps=len(steps), operations=ops, saves=saves, recalls=recalls,
                       body_bytes=len(old_body), compressed_body_bytes=len(new_body))
    require(splice(result, restore) == source, "edit outside a proof body")
    totals = {key: sum(row[key] for row in rows.values()) for key in next(iter(rows.values()))}
    require(len(result) < len(source) and totals["operations"] < totals["rpn_steps"],
            "no net compression")
    stats = dict(**totals, round_trips=len(rows), extension_bytes=len(source),
                 compressed_extension_bytes=len(result), extension_sha256=sha(source),
                 compressed_extension_sha256=sha(result), database_sha256=digest,
                 compressed_database_sha256=sha(base + result), database_bytes=len(data),
                 compressed_database_bytes=len(base) + len(result),
                 larger_bodies=sum(r["body_bytes"] < r["compressed_body_bytes"] for r in rows.values()))
    return result, stats, rows


def verify(path, labels, base_pin):
    reference_check(path, BUILD / "metamath", base_pin, len(labels), path.stem + ".c.log")
    job = subprocess.run([sys.executable, mmverify.__file__, path.name], cwd=BUILD,
                         capture_output=True, text=True)
    path.with_suffix(".mmverify.log").write_text(job.stdout + job.stderr)
    require(job.returncode == 0, job.stderr[-1400:])
    checked = [s[10:] for s in job.stderr.splitlines() if s.startswith("verifying ")]
    require(checked[-len(labels):] == list(labels) and
            len(checked) == base_pin["proofs"] + len(labels), "mmverify coverage mismatch")
    return dict(proofs=len(checked), axioms=base_pin["axioms"],
                mmverify="pass", metamath_exe="pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    base = (BUILD / "deps/set.mm/set.mm").read_bytes()
    pin = PIN["set.mm"]
    require(sha(base) == pin["sha256"], "wrong set.mm")
    report = json.loads((EVIDENCE / "report.json").read_bytes())
    name = "parallel"
    data = (BUILD / (name + ".mm")).read_bytes()
    suffix, full, rows = pack(base, data, report["artifact_sha256"], report["theorems"])
    require(full["rpn_steps"] == report["rpn_steps"] and len(rows) == report["added"],
            "original proof count differs")
    path = BUILD / (name + ".compressed.mm")
    path.write_bytes(base + suffix)
    (BUILD / (name + ".extension.mm")).write_bytes(suffix)
    (BUILD / "compression-by-label.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"Compressed {name}", full, flush=True)
    full.update(verify(path, rows, pin))
    require(path.read_bytes() == base + suffix, "compressed database changed")
    result = {"proof_scaffold": PIN["compression"]["commit"], "base_sha256": sha(base),
              "full": full}
    short = pin["before_mathboxes"]
    prefix, marker, _ = base.partition(b"$( Begin $[ set-mbox.mm $] $)")
    require(marker and sha(prefix) == short["sha256"], "wrong mathbox boundary")
    path = BUILD / "main-only.compressed.mm"
    path.write_bytes(prefix + suffix)
    result["without_upstream_mathboxes"] = dict(
        sha256=sha(prefix + suffix), **verify(path, rows, short))
    content = json.dumps(result, sort_keys=True, indent=2) + "\n"
    (BUILD / "compression.json").write_text(content)
    lock = EVIDENCE / "compression.json"
    if args.record:
        lock.write_text(content)
    else:
        require(lock.read_text() == content, "compression record differs")
    print(f"Verified compressed {name} and its secondary replay.")


if __name__ == "__main__":
    main()
