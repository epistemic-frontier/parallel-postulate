"""Verify the two alternate ppindep suffixes independently, with pinned inputs."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
TARGETS = ("ppindep", "ppflatne", "ppnegative")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("set_mm", type=Path)
    parser.add_argument("cayley_mm", type=Path)
    parser.add_argument("metamath", type=Path)
    args = parser.parse_args()
    lock = json.loads((HERE / "lock.json").read_bytes())
    pin = json.loads((HERE.parent / "sources.json").read_bytes())["set.mm"]
    base = args.set_mm.read_bytes()
    cayley = args.cayley_mm.read_bytes()
    require(hashlib.sha256(base).hexdigest() == pin["sha256"], "wrong set.mm")
    require(hashlib.sha256(cayley).hexdigest() == lock["cayley"]["sha256"], "wrong cayley.mm")
    for name, prefix in (
        ("Cayley-Parallel-Light.mm", base + cayley),
        ("Parallel-Postulate-42370.mm", base),
    ):
        data = prefix + (HERE / name).read_bytes()
        require(hashlib.sha256(data).hexdigest() == lock[name]["sha256"], name)
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "trial.mm").write_bytes(data)
            cmd = [str(args.metamath.resolve()), "set scroll continuous", "read trial.mm",
                   "verify proof *", *(f"show statement {k} /full" for k in TARGETS), "exit"]
            check = subprocess.run(cmd, cwd=folder, text=True, capture_output=True, check=True)
            report = check.stdout + check.stderr
        proofs = pin["proofs"] + lock[name]["proofs"]
        require("?" not in report and "All proofs in the database were verified" in report
                and "No errors were found" in report, report[-1500:])
        require(f'{pin["axioms"]} are $a and {proofs} are $p.' in report, "statement counts")
        require(report.count("Its mandatory hypotheses in RPN order are:\n  (None)") == 3
                and report.count("The statement and its hypotheses require the variables:  (None)") == 3,
                "unexpected open endpoint")
        print(f"{name} passed, {proofs} proofs and 3 closed endpoints")


if __name__ == "__main__":
    main()
