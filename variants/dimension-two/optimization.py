"""Reproduce the optional size experiment on the direct application only."""
from pathlib import Path
import json
import sys
from check import HERE, LOCK, PIN, ccheck, digest, require
from skfd.proof.optimize import optimize
from skfd.verifier import mmverify

def main():
    db = Path(sys.argv[1])
    exe = Path(sys.argv[2]).resolve()
    data = db.read_bytes()
    expected = json.loads((HERE / "evidence/optimization.json").read_bytes())
    require(digest(data)==expected["before_sha256"],"use the verified direct database")
    report = json.loads((HERE / "evidence/direct.json").read_bytes())
    scope = list(report["scaffold"]["new_proofs"])
    mmverify.verbosity = 0
    out = optimize(data,only=scope,endpoint="pp2indep",guard="uniform",sharing="logic",
                   helper_prefix="pp2share",max_helpers=16)
    require(digest(out.data)==expected["after_sha256"] and not out.report["regressions"],
            "optimizer did not reproduce the audited variant")
    local = b"\n".join((HERE / module).read_bytes() for module in ("common.mm","klein.mm","separation.mm"))
    require(digest(local)==LOCK["sha256"]["direct"] and data.endswith(local)
            and out.data.startswith(data[:-len(local)]),"an imported proof changed")
    root = db.parent / "optimized"
    root.mkdir(exist_ok=True)
    result = root / "optimized.mm"
    result.write_bytes(out.data)
    (root / "delta.mm").write_bytes(out.data[len(data)-len(local):])
    (root / "optimization.json").write_text(json.dumps(out.report,indent=2)+"\n")
    print(ccheck(exe,result,PIN,448+len(out.report["helpers"])))
    print(out.report["before"],out.report["after"])


if __name__=="__main__":
    main()
