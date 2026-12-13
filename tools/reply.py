"""Submit one author's own normal-RPN proof to an open local assignment."""
from __future__ import annotations

import json
from pathlib import Path
import sys

from skfd.verifier.axiom_audit import iter_mm_tokens


def submit(folder: Path, source: Path, worker: str) -> None:
    packet = json.loads((folder / "request.json").read_bytes())
    tokens = list(iter_mm_tokens(source.read_text()))
    pos = next(i for i, token in enumerate(tokens)
               if token == packet["target"] and tokens[i+1] == "$p")
    eq = tokens.index("$=", pos)
    proof = tokens[eq+1:tokens.index("$.", eq)]
    if not proof or proof[0] == "(" or "?" in proof:
        raise ValueError("supply normal RPN")
    reply = {"target": packet["target"], "base": packet["base"],
             "statement": tokens[pos+2:eq], "proof": proof}
    with (folder / "response.json").open("x") as out:
        print(json.dumps(reply, sort_keys=True), file=out)
    marker = folder / "worker.tmp"
    marker.write_text(worker + "\n")
    marker.rename(folder / "worker.id")


if __name__ == "__main__":
    submit(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
