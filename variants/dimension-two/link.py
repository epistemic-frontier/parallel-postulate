"""Install the four pinned units and check the compressed ProofScaffold output."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from check import HERE, LOCK, ROOT, PIN, CLOSED, affine, ccheck, digest, require


def link(database, cayley, exe, work):
    pins = LOCK["packages"]
    env = dict(os.environ, SKFD_PATH=str(work / "units"), PYTHONDONTWRITEBYTECODE="1")
    def skfd(*args):
        result = subprocess.run([sys.executable, "-m", "skfd.cli", *map(str,args)],
                                cwd=work,env=env,text=True,capture_output=True)
        require(result.returncode == 0, (result.stdout + result.stderr)[-2500:])
        return result.stdout
    require(digest(database.read_bytes()) == PIN["sha256"], "wrong set.mm")
    (work / ".skfd").write_text('active = ["python"]\n[verifiers.python]\ncommand = '
                                 +json.dumps(sys.executable)+'\nargs = ["-m", "skfd.verifier.mmverify"]\n')
    # Replay the provider manifest from lock.json's parallel-postulate snapshot.
    # The current wheel can require a newer tool and ship optional review rules.
    provider = work / "parallel-postulate"
    provider.mkdir()
    shutil.copyfile(HERE / "parallel-postulate.toml", provider / "pyproject.toml")
    shutil.copyfile(ROOT / "package.mm", provider / "package.mm")
    shutil.copytree(ROOT / "proofs", provider / "proofs")
    src = work / "affine"
    src.mkdir()
    (src / "package.mm").write_bytes(affine(cayley))
    (src / "pyproject.toml").write_text(
        '[project]\nname = "cayley-affine"\nversion = "0.1.0.dev0"\n'
        'requires-python = ">=3.11"\ndependencies = ["proof-scaffold==0.1.0"]\n\n'
        '[tool.skfd]\nentry = "package.mm"\nbuild-dependencies = ["setmm", "parallel-postulate"]\n\n'
        '[tool.skfd.dependency-sha256]\n'
        + "".join(f'{k} = "{pins[k]}"\n' for k in ("setmm","parallel-postulate")))
    names = ["setmm","parallel-postulate","cayley-affine","pp-dimension-two"]
    for i,(name,path) in enumerate(zip(names,[database,provider,src,HERE],strict=True)):
        flags = ["--name","setmm","--foundation"] if i == 0 else []
        unit = json.loads(skfd("install",path.resolve(),"--sha256",pins[name],*flags))
        require(unit["name"] == name and unit["sha256"] == pins[name] and
                not unit["pin_differences"] and unit["foundation"] == (i==0) and
                unit["dependencies"] == names[:i] and unit["dependency_sha256"] ==
                {dep:pins[dep] for dep in names[:i]}, "unexpected import at "+name)
        print("installed",name,pins[name],flush=True)
    print(skfd("lint",names[-1]).strip(),flush=True)
    skfd("verify",names[-1],"--level","1","--compressed")
    stem = work / "target" / (names[-1] + "_full.compressed")
    artifact = Path(str(stem)+".mm")
    log = json.loads(Path(str(stem)+".units.json").read_bytes())
    require(log["build_order"] == names and not log["pin_differences"] and
            [x["sha256"] for x in log["units"]] == [pins[k] for k in names] and
            log["sha256"] == digest(artifact.read_bytes()), "linked artifact mismatch")
    text = artifact.read_text()
    for label,body in CLOSED.items():
        goals = re.findall(r'(?m)^\s*'+label+r'\s+\$p\s+(.*?)\$=',text,re.S)
        require(len(goals)==1 and goals[0].split()==["|-",*body.split()],label)
    # The linker removes comments. Inspect the literal statements above.
    info = ccheck(exe,artifact,PIN,448,targets=())
    # Preserve the linker and C evidence after the temporary unit path closes.
    (work.parent / "units.json").write_text(json.dumps(log,indent=2,sort_keys=True)+"\n")
    (work.parent / "linked.log").write_bytes(artifact.with_suffix(".log").read_bytes())
    return dict(info, build_order=names, pins=pins, pin_differences=[], mmverify="pass",
                exact_statements=sorted(CLOSED))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("setmm",type=Path)
    parser.add_argument("cayley",type=Path)
    parser.add_argument("metamath",type=Path)
    parser.add_argument("--out",type=Path,default=ROOT / "build" / "dimension-two" / "linked")
    args=parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.out) as temp:
        info=link(args.setmm.resolve(),args.cayley.resolve(),args.metamath.resolve(),Path(temp).resolve())
    (args.out / "report.json").write_text(json.dumps(info,indent=2)+"\n")
    print("Compressed artifact passed both verifiers",info["sha256"])
