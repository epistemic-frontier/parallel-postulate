"""Replay one of the two planar model-separation proofs. No network access."""
from __future__ import annotations

import argparse
from dataclasses import replace
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PIN = json.loads((ROOT / "sources.json").read_text())["set.mm"]
LOCK = json.loads((HERE / "lock.json").read_text())
MODEL = "( EEG ` 2 )"
CLASS = r"""( ( TarskiG i^i ( `' TarskiGDim>= " { 2 } ) ) \ ( `' TarskiGDim>= " { 3 } ) )"""
POS = f"( {CLASS} i^i TarskiGE ) =/= (/)"
NEG = f"( {CLASS} \\ TarskiGE ) =/= (/)"
CLOSED = {
    "ppflatld": MODEL + " TarskiGDim>= 2",
    "ppflatud": "-. " + MODEL + " TarskiGDim>= 3",
    "ppflat2": MODEL + " e. " + CLASS,
    "pp2flatne": POS,
    "pp2kleinne": NEG,
    "pp2indep": f"( {POS} /\\ {NEG} )",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def checked(data, key):
    require(digest(data) == LOCK["sha256"][key], f"changed input {key}")
    return data


def affine(hc):
    # Keep the ten affine-order assertions and the entire first local block.
    raw = checked((hc / "proofs/affine-order.mm").read_bytes(), "affine-order.mm")
    bis = checked((hc / "proofs/bisectors.mm").read_bytes(), "bisectors.mm")
    return checked(raw + bis[:bis.index(b"$}")+3], "affine")


def imports(hc, route):
    if route == "direct":
        order = (ROOT / "proofs/order").read_text().split()
        orig = b"\n".join((ROOT / "proofs" / (k + ".mm")).read_bytes() for k in order)
        prefix = b"\n" + checked(orig, "original") + b"\n" + affine(hc)
        module = "klein.mm"
    else:
        paths = re.findall(r"\$\[ (proofs/[a-z-]+\.mm) \$\]", (hc / "package.mm").read_text())
        core = checked(b"".join((hc / p).read_bytes() for p in paths), "cayley")
        app = (hc / "applications/parallel-postulate/package.mm").read_bytes()
        prefix = core + checked(app, "application")
        module = "ray.mm"
    return prefix, module


def assemble(hc, route):
    prefix, module = imports(hc, route)
    extra = b"\n".join((HERE / p).read_bytes() for p in ("common.mm", module, "separation.mm"))
    checked(extra, route)
    return prefix, extra


def ccheck(exe, path, counts, n, targets=("pp2indep",)):
    cmd = [str(exe), "set scroll continuous", f"read {path.name}", "verify proof *",
           *(f"show statement {k} /full" for k in targets), "exit"]
    proc = subprocess.run(cmd, cwd=path.parent, text=True, capture_output=True, check=True)
    log = proc.stdout + proc.stderr
    (path.with_suffix(".log")).write_text(log)
    proof_count = counts["proofs"] + n
    require("?" not in log and "No errors were found" in log and
            "All proofs in the database were verified" in log and
            f'{counts["axioms"]} are $a and {proof_count} are $p.' in log, log[-2300:])
    text = " ".join(log.split())
    for phrase in ("Its mandatory hypotheses in RPN order are:",
                   "The statement and its hypotheses require the variables:"):
        require(text.count(phrase + " (None)") == len(targets), "open endpoint")
    return {"proofs": proof_count, "axioms_and_syntax": counts["axioms"],
            "sha256": digest(path.read_bytes()), "metamath_exe": "pass"}


def controls(exe, work, base, suffix):
    """A successful read with an invalid proof must be rejected at the chosen label."""
    mutations = [
        ("pp2kcol", b"pp2kcol.12 $e |- ( ph -> U =/= V )", b"pp2kcol.12 $e |- ( ph -> U = V )"),
        ("pp2col", b"pp2col.9 $e |- ( ph -> U =/= V )", b"pp2col.9 $e |- ( ph -> U = V )"),
        ("ppflatud", b"ppflatud $p |- -. ( EEG ` 2 ) TarskiGDim>= 3", b"ppflatud $p |- -. ( EEG ` 2 ) TarskiGDim>= 2"),
        ("pp2indep", b"pp2flatne pp2kleinne pm3.2i", b"pp2flatne pp2flatne pm3.2i"),
    ]
    path = work / "mutant.mm"
    rejected = []
    for label, old, new in mutations:
        require(suffix.count(old) == 1, f"mutation {label} no longer exact")
        path.write_bytes(base + suffix.replace(old, new))
        p = subprocess.run([str(exe), "set scroll continuous", "read mutant.mm",
                            f"verify proof {label}", "exit"], cwd=work, text=True,
                           capture_output=True, check=True)
        log = p.stdout + p.stderr
        (work / (label + ".negative.log")).write_text(log)
        require("No errors were found" in log and "?Error" in log and
                f'label "{label}"' in " ".join(log.split()), f"unexpected control {label}: {log[-700:]}")
        rejected.append(label)
    path.unlink()
    return rejected


def attempt(env, proof):
    from skfd.proof.session import ProofSession
    job = ProofSession(replace(env, proof=())).start_attempt(
        expected_contract_digest=env.anchors.contract_digest)
    job.replace_steps(0, 0, tuple(proof), revision=0)
    return job.check()


def audit(data, prefix, extra, route):
    from skfd.proof.cost import CostIndex
    from skfd.proof.slice import TheoremSlice
    from skfd.verifier import mmverify
    from skfd.verifier.axiom_audit import iter_mm_tokens
    mmverify.verbosity = 0
    def names(raw):
        tokens = list(iter_mm_tokens(raw.decode()))
        directives = {x for x in tokens if x.startswith("$")}
        require(directives <= {"${","$}","$e","$p","$d","$.","$="} and "?" not in tokens,
                "non-proof directive or incomplete proof")
        return {tokens[i-1] for i, t in enumerate(tokens) if t == "$p"}
    ext, initial = names(extra), names(prefix)
    expected = LOCK["routes"][route]
    require(len(ext) == expected["added"] and len(initial) == expected["imports"], "wrong proof counts")
    idx = CostIndex.read(data)  # calls mmverify for every proof, including the foundation
    db = idx.entries
    require(sum(v.proof_hash is None for v in db.values()) == PIN["axioms"], "new axiom")
    require(len(db) == PIN["axioms"] + PIN["proofs"] + len(ext | initial), "incomplete replay")
    def conclusion(k):
        return db[k].contract.conclusion
    for label, text in CLOSED.items():
        f = db[label].contract
        require(not f.hypotheses and not f.disjoint and f.conclusion == tuple(("|- " + text).split()),
                f"changed closed contract {label}")
    for tail, text in [("g", "TarskiG"), ("ge", "TarskiGE")]:
        require(conclusion("ppflat" + tail) == tuple(f"|- {MODEL} e. {text}".split()), "wrong flat witness")
    disk = conclusion("ppkleing")[1:-2]
    require(digest(" ".join(disk).encode()) == LOCK["sha256"]["disk"], "changed Klein structure")
    for k, tail in {"ppkleing":"e. TarskiG","ppkleinnot":"e/ TarskiGE",
                    "ppkleinld":"TarskiGDim>= 2","ppkleinud":"TarskiGDim>= 3",
                    "ppklein2":"e. " + CLASS}.items():
        frame = db[k].contract
        lead = ("|-", "-.") if k == "ppkleinud" else ("|-",)
        require(frame.conclusion == lead + disk + tuple(tail.split()) and
                all(h.kind == "$f" and h.formula[0] == "setvar" for h in frame.hypotheses),
                f"changed structure or leaked premise at {k}")
    def reachable(label):
        seen, todo = set(), [label]
        while todo:
            k = todo.pop()
            if k not in seen:
                seen.add(k)
                todo.extend(db[k].cost.dependencies)
        return seen
    flat, klein = reachable("ppflatud"), reachable("ppkleinud")
    live = reachable("pp2indep")
    must = set("ppflatg ppflatge ppkleing ppkleinnot ppflatld ppkleinld ppflatud ppkleinud ppflat2 ppklein2 pp2dim pp2upper istrkg2ld istrkg3ld".split())
    require(must <= live and ext <= live, "incomplete separation")
    require(not live.intersection({"axtgupdim2","axtgupdim2ALTV","axupdim","ppindep"}), "unexpected shortcut")
    require({"pp2polar","pp2normal","ppbt2w","hcplane","brcgr","ecgrtg"} <= flat, "wrong Euclidean proof")
    path = ({"pp2ksqrt","pp2kline","pp2knz","ppliftquot","hclinear","hcplane","ppdiskmixpos"}
            if route == "direct" else {"hckleinupper","hcupper","hcbisect","hcplane","hcaxisne"})
    require(path <= klein, f"missing Klein proof nodes {path-klein}")
    require({"hcproper","hccoincident","hcvertical","hcsloped"} <= flat & klein, "missing affine cases")
    checks = {}
    for env in TheoremSlice._scan(data, ext, idx.sha256, None, {}, None):
        ok = attempt(env, env.proof)
        bad = attempt(env, env.proof[:-1])
        require(ok.status == "accepted_locally" and bad.status == "rejected", env.target)
        checks[env.target] = {"rpn":len(env.proof), "contract":env.anchors.contract_digest,
                              "truncation":bad.diagnostic.code,
                              "calls":sorted(db[env.target].cost.dependencies & (initial | ext))}
    require(set(checks) == ext and sum(t["rpn"] for t in checks.values()) == expected["rpn"], "missing local checks")
    return {"mmverify":"pass", "proofsession_accepted":len(checks),"truncated_rejected":len(checks),
            "new_axioms":0,"disk_sha256":LOCK["sha256"]["disk"],
            "closed":CLOSED, "live_extension_proofs":len(live & (initial|ext)),
            "ax_labels":sorted(k for k in db["pp2indep"].cost.axioms if k.startswith("ax-")),
            "new_proofs":checks}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("setmm",type=Path)
    p.add_argument("cayley",type=Path)
    p.add_argument("metamath",type=Path)
    p.add_argument("--out",type=Path,default=ROOT / "build" / "dimension-two")
    p.add_argument("--route",choices=["direct","ray"],default="direct")
    p.add_argument("--quick",action="store_true",help="C only, omit ProofScaffold and mutations")
    args = p.parse_args()
    base, exe = args.setmm.read_bytes(), args.metamath.resolve()
    require(digest(base) == PIN["sha256"], "incorrect set.mm")
    pre = base.partition(b"$( Begin $[ set-mbox.mm $] $)")[0]
    require(digest(pre) == PIN["before_mathboxes"]["sha256"],"wrong boundary")
    route = args.route
    prefix, extra = assemble(args.cayley,route)
    suffix = prefix + extra
    n = LOCK["routes"][route]["added"] + LOCK["routes"][route]["imports"]
    work = args.out / route
    work.mkdir(exist_ok=True,parents=True)
    (work / "extension.mm").write_bytes(suffix)
    path = work / "full.mm"
    data = base + suffix
    path.write_bytes(data)
    report = {"route":route,"extension_sha256":digest(suffix),"full":ccheck(exe,path,PIN,n,CLOSED)}
    if route == "direct":
        core = work / "main.mm"
        core.write_bytes(pre + suffix)
        report["before_mathboxes"] = ccheck(exe,core,PIN["before_mathboxes"],n,CLOSED)
        if not args.quick:
            report["mutations_rejected"] = controls(exe,work,pre,suffix)
    print(route, "C passed",report,flush=True)
    if not args.quick:
        report["scaffold"] = audit(data,prefix,extra,route)
        print(route,"ProofScaffold passed",len(report["scaffold"]["new_proofs"]),flush=True)
    (work / "report.json").write_text(json.dumps(report,indent=2)+"\n")

if __name__ == "__main__":
    main()
