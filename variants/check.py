"""Check one genuine ProofScaffold import and the independent compact proof."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ENDPOINTS = ("ppindep", "ppflatne", "ppnegative")
CORE, APP, TEST = "hyperbolic-cayley-model", "parallel-postulate", "parallel-consumer"
ORDER = ["setmm", CORE, APP, TEST]
DEPS = [[], ["setmm"], ["setmm", CORE], [APP]]


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def check_c(
    exe: Path, artifact: Path, axioms: int, count: int, targets: tuple[str, ...]
) -> None:
    cmd = [
        str(exe),
        "set scroll continuous",
        f"read {artifact.name}",
        "verify proof *",
        *(f"show statement {k} /full" for k in targets),
        "exit",
    ]
    check = subprocess.run(
        cmd, cwd=artifact.parent, text=True, capture_output=True, check=True
    )
    report = check.stdout + check.stderr
    # The linker omits comments. Only SHOW can warn about these named
    # targets after a successful verification. Reject every other diagnostic.
    verified = "All proofs in the database were verified"
    before, success, after = report.partition(verified)
    require(
        bool(success) and "No errors were found" in before and "?" not in before,
        before[-1500:],
    )
    allowed = {f'?Warning: Statement "{k}" has no comment' for k in targets}
    unexpected = [s for s in after.splitlines() if "?" in s and s not in allowed]
    require(not unexpected, "\n".join(unexpected[:5]))
    require(f"{axioms} are $a and {count} are $p." in report, "statement counts")
    text = " ".join(after.split())
    for title in (
        "Its mandatory hypotheses in RPN order are:",
        "The statement and its hypotheses require the variables:",
    ):
        require(
            text.count(title + " (None)") == len(targets),
            "unexpected open endpoint",
        )
    print(f"{artifact.name} passed, {count} proofs and {len(targets)} closed targets")


def link(work: Path, inputs: list[Path], pins: dict[str, str]) -> Path:
    env = dict(os.environ, SKFD_PATH=str(work / "units"), PYTHONDONTWRITEBYTECODE="1")

    def skfd(*args: str) -> str:
        proc = subprocess.run(
            [sys.executable, "-m", "skfd.cli", *args],
            env=env,
            cwd=work,
            text=True,
            capture_output=True,
        )
        require(proc.returncode == 0, (proc.stdout + proc.stderr)[-3500:])
        return proc.stdout

    # Use the installed ProofScaffold verifier independently of the user's configuration.
    (work / ".skfd").write_text(
        'active = ["pp-python"]\n[verifiers.pp-python]\ncommand = '
        + json.dumps(sys.executable)
        + '\nargs = ["-m", "skfd.verifier.mmverify"]\n'
    )
    for name, path, deps in zip(ORDER, inputs, DEPS, strict=True):
        opts = ["--name", name, "--foundation"] if name == "setmm" else []
        receipt = json.loads(
            skfd("install", str(path.resolve()), "--sha256", pins[name], *opts)
        )
        require(
            receipt["name"] == name
            and receipt["language"] == "mm"
            and receipt["foundation"] == (name == "setmm")
            and not receipt["pin_differences"]
            and receipt["dependencies"] == deps
            and receipt["dependency_sha256"] == {k: pins[k] for k in deps},
            f"wrong proof interface for {name}",
        )
    for name in [APP, TEST]:
        skfd("lint", name)
    skfd("verify", TEST, "--level", "1", "--compressed")
    stem = work / "target" / (TEST + "_full.compressed")
    linked = Path(str(stem) + ".mm")
    log = json.loads(Path(str(stem) + ".units.json").read_bytes())
    require(
        log["build_order"] == ORDER
        and not log["pin_differences"]
        and [u["sha256"] for u in log["units"]] == [pins[k] for k in ORDER]
        and log["sha256"] == hashlib.sha256(linked.read_bytes()).hexdigest(),
        "unexpected link receipt",
    )
    print("mmverify passed. Linked units", ", ".join(ORDER))
    return linked


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("set_mm", type=Path)
    parser.add_argument("metamath", type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--cayley",
        type=Path,
        help="root of the Cayley checkout with the optional application",
    )
    group.add_argument("--wheels", type=Path, nargs=2, metavar=("CORE", "APP"))
    args = parser.parse_args()
    lock = json.loads((HERE / "lock.json").read_bytes())
    pin = json.loads((HERE.parent / "sources.json").read_bytes())["set.mm"]
    base = args.set_mm.read_bytes()
    require(hashlib.sha256(base).hexdigest() == pin["sha256"], "wrong set.mm")
    origins = args.wheels or [
        args.cayley,
        args.cayley / Path(lock[APP]["entry"]).parent,
    ]
    exe = args.metamath.resolve()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        linked = link(
            work, [args.set_mm, *origins, HERE / "consumer"], lock["payload_sha256"]
        )
        # ppcheck is a single imported theorem call, independent of the seven shipped proofs.
        check_c(
            exe,
            linked,
            pin["axioms"],
            pin["proofs"] + lock[APP]["proofs"] + 1,
            (*ENDPOINTS, "ppcheck"),
        )
        name = "Parallel-Postulate-42370.mm"
        data = base + (HERE / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == lock[name]["sha256"], name)
        path = work / "standalone.mm"
        path.write_bytes(data)
        check_c(
            exe, path, pin["axioms"], pin["proofs"] + lock[name]["proofs"], ENDPOINTS
        )


if __name__ == "__main__":
    main()
