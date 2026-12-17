# Five points and the parallel postulate

**English** · [简体中文](README.zh-CN.md)

[**`ppnegative`**](proofs/total.mm#L401) proves `⊢ (TarskiG ∖ TarskiGE) ≠ ∅`. Five points witness the failure of Euclid’s axiom A10 in the real Beltrami–Klein disk. The entire disk satisfies the neutral axioms of [`df-trkg`](https://us.metamath.org/mpeuni/df-trkg.html), including full continuity.

[`ppflatne`](proofs/flat.mm#L40) gives the other witness, the Euclidean plane, in `TarskiG ∩ TarskiGE`. [`ppindep`](proofs/total.mm#L453) combines the two results, answering the [model-separation question in set.mm #787](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392).

**Scope.** The two models establish model-theoretic independence in the [pinned `set.mm`](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm). No separate proof calculus or syntactic unprovability claim is formalized. `df-trkg` omits both dimension axioms. [`ppkleinld`](proofs/dim.mm#L374) proves the lower bound A8 (`TarskiGDim>= 2`) for the disk. The upper bound A9 remains outside the formalization.

## Mathematical Highlights

**Stronger-than-first-order continuity.** A11 in [`df-trkgb`](https://us.metamath.org/mpeuni/df-trkgb.html) quantifies over all pairs of subsets of the point set (`~P p`). This is full second-order Dedekind continuity expressed in set theory. It implies every instance of [Tarski’s first-order schema](https://www.corelab.ntua.gr/studygroup/Tarski_ElGeom.pdf) for definable sets. The converse fails even for the plane over the real algebraic numbers, where the cut at $\pi$ has no separator. The disk [satisfies A11](proofs/dcont.mm#L26-L27) and still violates A10.

**Pure betweenness obstruction.** [`ppantistruct`](proofs/klein.mm#L38-L47) leaves both `dist` and `LineG` unrestricted. In the open disk of radius three, the diagonals of the square with vertices $(\pm2,\pm2)$ meet at the origin, satisfying the premise of A10. The conclusion would extend the two sides from $(-2,-2)$ to $A=(a,-2)$ and $B=(-2,b)$ so that $(2,2)=sA+tB$ for $s,t\ge0$ and $s+t=1$. Since $a,b<3$, adding the coordinate bounds gives

$$
2=sa-2t\le 3s,\qquad 2=-2s+tb\le 3t\qquad\Longrightarrow\qquad 4\le 3(s+t)=3.
$$

## Why This Proof Path?

1. **Why a real disk?** A10 holds vacuously for a point and by order on a line. Given two distinct points, segment construction (A4) lets us repeatedly copy a nondegenerate segment beyond an endpoint. The resulting intervals from a fixed origin are [nested](https://us.metamath.org/mpeuni/tgbtwnexch.html) and [strictly increasing](https://us.metamath.org/mpeuni/tgbtwnswapid.html), ruling out finite countermodels. A nonstandard coordinate field with gaps would violate A11.
2. **Why Klein coordinates?** Poincaré geodesics generally follow circular arcs. The Klein disk inherits [whole Euclidean segments](proofs/seg.mm#L268-L269). Convexity keeps the [Pasch intersection](proofs/paschfinal.mm#L130) (A7) inside the disk. For A11, a separator for two nonempty sets lies on a segment joining them, hence inside the disk as well.
3. **Why five points?** [`df-trkge`](https://us.metamath.org/mpeuni/df-trkge.html) asks for two endpoints. Excluding every such pair directly avoids defining parallelism and deriving Playfair’s axiom from A10.

## Reviewer's Map & Scope

**Machine verification.** The reference verifier [`metamath-exe`](sources.json) checked all 363 new theorems (136,958 normal RPN proof tokens) against the pinned database. The extension adds no `$a` statements, constants or variables. The [report](evidence/report.json) records the three closed conclusions, their empty mandatory frames and their axiom dependencies.

**Mathematical review.** Most of the proof establishes neutrality. In particular, [A4](docs/proof.md#a4-constructs-the-extension) constructs an extension inside the bounded disk and [A5](docs/proof.md#a5-recovers-the-same-two-coefficients) recovers the same coefficients from congruences. Each count below includes the named theorem and its distinct project dependencies. The two groups share 3,411 tokens.

| Entry point | RPN tokens | What to check |
|---|---:|---|
| [`ppmodel`](proofs/total.mm#L6-L21) | 107,654 | Membership in `TarskiG` requires A1–A7, A11 and the line condition. A1–A5 use equality of squared normalized Lorentz pairings for hyperbolic congruence. The `dist` value on the diagonal is 1. |
| [`ppantistruct`](proofs/klein.mm#L38-L47) | 14,210 | The carrier and affine intervals alone exclude membership in `TarskiGE`. See the [coordinate bound](proofs/arith.mm#L112-L120) and the [missing endpoints](proofs/obstruction.mm#L125-L133). |

If you accept the `ppmodel` interface, the 14,210 tokens for `ppantistruct` cover the [entire A10 obstruction](docs/proof.md#five-points-and-a-missing-chord). Finally, check that [`ppkleing`](proofs/total.mm#L40) and [`ppkleinnot`](proofs/klein.mm#L67) describe the same structure when [`ppkleinmem`](proofs/total.mm#L115) combines them.

| Documentation | English | 简体中文 |
|---|---|---|
| Geometry and theorem map | [Proof guide](docs/proof.md) | [证明导读](docs/proof.zh-CN.md) |
| ProofScaffold and verification | [Collaboration and replay](docs/collaboration.md) | [协作与重放](docs/collaboration.zh-CN.md) |

## ProofScaffold package

This native proof package imports the pinned `setmm` foundation. Its 363 theorems include `ppindep` and [`ppf1fd`](proofs/compat.mm), a deduction that an injection is a function. The [Riemann mapping package](https://github.com/epistemic-frontier/riemann-mapping-theorem) uses the latter in four proofs. The geometry package has no reverse dependency.

Use ProofScaffold 0.1.0 with the [pinned database](sources.json) saved as `../set.mm`. Run from this checkout using a fresh proof path.

```sh
export SKFD_PATH="$PWD/.skfd-packages"
skfd install ../set.mm --name setmm --foundation
python3 tools/package.py
skfd install .
skfd lint parallel-postulate
skfd format --check .
skfd verify parallel-postulate --level 1 --compressed
skfd index build parallel-postulate
```

[pyproject.toml](pyproject.toml) declares the [entry](package.mm), direct imports and expected payload hashes. `uv build` also produces a wheel for `skfd install`. The entry follows the 61 modules in `proofs/order`. This build checks 48,981 theorems including the 48,618 upstream proofs. Run `python3 tools/package.py --write` to regenerate the package sources after reviewing a change. Keep the archived sources and evidence for the original replay unchanged.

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
