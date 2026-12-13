# Five points and the parallel postulate

**English** · [简体中文](README.zh-CN.md)

A local Metamath proof of the [model-separation target in set.mm #787](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392). The proof constructs a single structure in `TarskiG` and outside `TarskiGE`. It also specializes the existing Euclidean witness to dimension two.

| Label | Statement in set.mm |
|---|---|
| [ppflatne](proofs/flat.mm) | `⊢ (TarskiG ∩ TarskiGE) ≠ ∅` |
| [ppnegative](proofs/total.mm) | `⊢ (TarskiG ∖ TarskiGE) ≠ ∅` |
| [ppindep](proofs/total.mm) | The conjunction of both statements |

All three statements have empty mandatory frames. Their exact ASCII forms, reachable axiom labels and proof counts appear in [evidence/report.json](evidence/report.json). No new axioms, definitions, constants or variables are introduced. Every added theorem has a complete normal RPN proof. All project `.mm` files use English comments.

## What the model proves

The open disk of radius three has affine segments. Congruence is equality of the squared normalized Lorentz pairing. The four corners `(±2,±2)` and their centre satisfy the premise of A10. Any proposed endpoints for its conclusion force the impossible inequality `4 ≤ 3`. The proof separately verifies each defining condition of `TarskiG` on the identical disk structure, including the line component, arbitrary segment construction, the five-segment axiom and full set continuity.

This is model separation in the set theory of the [pinned database](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm). The definition `df-trkg` leaves A8 and A9 separate. [ppkleinld](proofs/dim.mm) additionally proves A8 for the disk. The formal scope excludes A9, a derivability predicate for a separate calculus, and the full range of ordered fields and parameters in the manuscripts.

Read the [proof guide](docs/proof.md) for the geometry and theorem map, and the [collaboration record](docs/collaboration.md) for the six proof authors, the integration work and the verification boundary.

| Documentation | English | 简体中文 |
|---|---|---|
| Geometry and theorem map | [Proof guide](docs/proof.md) | [证明导读](docs/proof.zh-CN.md) |
| ProofScaffold and verification | [Collaboration and replay](docs/collaboration.md) | [协作与重放](docs/collaboration.zh-CN.md) |

## Replay

With Python 3.11+, Git, Bash and a C compiler, run the following from this repository. This route fetches the exact source revisions in [sources.json](sources.json). The separate verification archive includes offline dependencies and a top-level `verify.sh`.

```sh
bash tools/replay.sh
```

The replay verifies the complete extension of `set.mm` with both `mmverify.py` and the Metamath C program. It also verifies the same extension appended before any upstream user mathboxes. ProofScaffold checks each added proof and six deliberately truncated controls. The replay checks the original axiom frames and compares the resulting report with the committed one.

For direct inspection after replay, run the following from the project root.

```sh
cd build
./metamath 'set scroll continuous' 'read parallel.mm' 'verify proof *' \
  'show statement ppnegative /full' 'show statement ppindep /full' 'exit'
```

[proofs/order](proofs/order) is the ordered manifest. Concatenating the pinned database and exactly those fragments with a newline between adjacent files produces `build/parallel.mm`. The normal RPN files are the proof sources. No proof search, agent access or generated proof oracle is needed for replay.

## Mathematical sources

Two manuscripts by Mingli Yuan, with reserved Hexagon identifiers and under review at project initialization, motivate this construction.

- **hexagon:2612.01755v1** · Five points and the parallel postulate: an algebraic proof of independence in Tarski geometry
- **hexagon:2612.01745v1** · The Cayley model of arithmetic expression geometry: cyclic readings and integral hyperbolic coordinates

The first manuscript specifies the Tarski construction and the second supplies the Cayley background of the five-point choice. The proof uses the real disk and verifies the chosen coordinates directly. The authorship and verification records here describe this local formalization. They do not assert upstream acceptance or publication.
