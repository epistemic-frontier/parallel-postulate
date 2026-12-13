"""Collect named theorem proofs via ProofScaffold's host file transport.

The default team release pipeline edits an already verified normal-RPN
seed. We have new theorems, and set.mm itself contains compressed proofs.
We reuse Assignment and host(), then run a separate whole-database check.
This collector does not emit an L4 release record.
"""
from __future__ import annotations

import asyncio
import hashlib
import json
from pathlib import Path
import sys

from skfd.proof.agent_team import Assignment, host

BASE = "32a75a33dc781e89c03878a0965294b71a408a632d3dfc958e435f27deaa1767"
JOBS = {
    "ppflatne": "Euclidean intersection is inhabited",
    "ppnegax": "Five inputs and nonexistence of the two witnesses refute A10",
    "ppdiskxy": "Both coordinates in the radius-three disk are below three",
    "ppsepno": "The bounded ray coordinates exclude convex interpolation",
    "pprayex": "Eliminate the weights in the horizontal ray",
    "ppmraw": "Assemble the neutral structure from component obligations",
}


async def receive(root: Path, label: str, goal: str) -> dict[str, object]:
    directory = root / label
    directory.mkdir()
    packet = json.dumps(
        {"target": label, "goal": goal, "base": BASE, "schema": "pp.request.v1"},
        sort_keys=True,
    ).encode()
    (directory / "request.json").write_bytes(packet)
    job = Assignment(label, 1, directory, packet, None, None)
    reply = await asyncio.wait_for(host(job), timeout=1800)
    item = json.loads(reply.response)
    if not reply.worker_id or item["target"] != label or item["base"] != BASE:
        raise ValueError(f"{label}: wrong assignment")
    if not isinstance(item["proof"], list) or not item["proof"]:
        raise ValueError(f"{label}: empty reply")
    print(f"received {label} from {reply.worker_id}", flush=True)
    return {"worker": reply.worker_id, "target": label,
            "request": hashlib.sha256(packet).hexdigest(),
            "response": hashlib.sha256(reply.response).hexdigest()}


async def main(root: Path) -> None:
    root.mkdir()
    replies = await asyncio.gather(*(receive(root, *job) for job in JOBS.items()))
    if len({r["worker"] for r in replies}) != len(replies):
        raise ValueError("expected distinct workers")
    (root / "receipts.json").write_text(json.dumps(replies, indent=2) + "\n")


if __name__ == "__main__":
    asyncio.run(main(Path(sys.argv[1])))
