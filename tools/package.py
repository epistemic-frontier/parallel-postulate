"""Check or regenerate the package entry without modifying the audited proofs."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"


def files() -> dict[Path, str]:
    order = (PROOFS / "order").read_text().split()
    if len(set(order)) != len(order) or set(order) != {
        p.stem for p in PROOFS.glob("*.mm")
    }:
        raise ValueError("proofs/order must list every source exactly once")
    header = "$( Generated from proofs/order by tools/package.py. $)\n"
    return {
        ROOT / "package.mm": header
        + "".join(f"$[ proofs/{name}.mm $]\n" for name in order)
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for path, text in files().items():
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(text.encode())
        elif not path.is_file() or path.read_bytes() != text.encode():
            raise SystemExit(
                f"Stale {path.name}. Review changes and run tools/package.py --write"
            )
