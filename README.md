# Five points and the parallel postulate

**English** · [简体中文](README.zh-CN.md)

[Citation](CITATION.cff) · [Authorship and provenance](AUTHORSHIP_AND_PROVENANCE.md) · [AI contributions](docs/AI_ATTRIBUTION.md)

[**`pp2indep`**](variants/dimension-two/separation.mm#L231) proves model-theoretic independence of Euclid’s axiom A10 in **two-dimensional neutral geometry with full continuity**. Five points in the real Beltrami–Klein disk witness the failure of A10. The Euclidean plane satisfies A10. Both models satisfy the dimension axioms A8 and A9.

| Model | A8 · Lower dimension | A9 · Upper dimension | A10 · Euclid’s axiom |
|---|---|---|---|
| Euclidean plane | [`ppflatld`](variants/dimension-two/common.mm#L5) | [`ppflatud`](variants/dimension-two/common.mm#L853) | [Holds · `ppflatge`](proofs/flat.mm#L25) |
| Klein disk of radius 3 | [`ppkleinld`](proofs/dim.mm#L329) | [`ppkleinud`](variants/dimension-two/klein.mm#L661) | [Fails · `ppkleinnot`](proofs/klein.mm#L67) |

The [two-dimensional application](variants/dimension-two/README.md) restricts `TarskiG` to structures satisfying `TarskiGDim>= 2` and failing `TarskiGDim>= 3`. The [pinned `set.mm`](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm) defines `TarskiG` independently of these two conditions. The closed theorem exhibits a model on each side of A10. No separate proof calculus or syntactic unprovability claim is formalized.

**Original result.** [`ppnegative`](proofs/total.mm#L214) proves `⊢ (TarskiG ∖ TarskiGE) ≠ ∅` and [`ppflatne`](proofs/flat.mm#L40) gives a witness in `TarskiG ∩ TarskiGE`. [`ppindep`](proofs/total.mm#L266) combines them, answering the [model-separation question in set.mm #787](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392). The original 400-proof package and the [seven-proof application and compact proof](variants/README.md) retain their existing interfaces. The [test consumer](variants/consumer/check.mm) imports `ppindep` in one step.

## Mathematical Highlights

**Why A9 holds.** For distinct sites $U,V$, all points equidistant from them lie on a single line. In the disk put $h_X=\sqrt{9-\|X\|^2}$. Taking positive square roots in the Cayley congruence test gives [the affine equation](variants/dimension-two/klein.mm#L249)

$$
X\cdot(h_V U-h_U V)=9(h_V-h_U).
$$

If the normal vanished, any solution would force $h_U=h_V>0$ and hence $U=V$. In the plane, [polarization](variants/dimension-two/common.mm#L597) gives the normal $U-V$. In both cases one of any three equidistant points lies between the other two, including coincident points. [`pp2upper`](variants/dimension-two/common.mm#L132) rules out a dimension-three witness.

**Stronger-than-first-order continuity.** A11 in [`df-trkgb`](https://us.metamath.org/mpeuni/df-trkgb.html) quantifies over all pairs of subsets of the point set (`~P p`). This is full second-order Dedekind continuity expressed in set theory. It implies every instance of [Tarski’s first-order schema](https://www.corelab.ntua.gr/studygroup/Tarski_ElGeom.pdf) for definable sets. The converse fails even for the plane over the real algebraic numbers, where the cut at $\pi$ has no separator. The disk [satisfies A11](proofs/dcont.mm#L26-L27) and still violates A10.

**Pure betweenness obstruction.** [`ppantistruct`](proofs/klein.mm#L38-L47) leaves both `dist` and `LineG` unrestricted. In the open disk of radius three, the diagonals of the square with vertices $(\pm2,\pm2)$ meet at the origin, satisfying the premise of A10. The conclusion would extend the two sides from $(-2,-2)$ to $A=(a,-2)$ and $B=(-2,b)$ so that $(2,2)=sA+tB$ for $s,t\ge0$ and $s+t=1$. Since $a,b<3$, adding the coordinate bounds gives

$$
2=sa-2t\le 3s,\qquad 2=-2s+tb\le 3t\qquad\Longrightarrow\qquad 4\le 3(s+t)=3.
$$

## Why This Proof Path?

1. **Why a real disk?** A10 holds vacuously for a point and by order on a line. Given two distinct points, segment construction (A4) lets us repeatedly copy a nondegenerate segment beyond an endpoint. The resulting intervals from a fixed origin are [nested](https://us.metamath.org/mpeuni/tgbtwnexch.html) and [strictly increasing](https://us.metamath.org/mpeuni/tgbtwnswapid.html), ruling out finite countermodels. A nonstandard coordinate field with gaps would violate A11.
2. **Why Klein coordinates?** Poincaré geodesics generally follow circular arcs. The Klein disk inherits [whole Euclidean segments](proofs/seg.mm#L268-L269). Convexity keeps the [Pasch intersection](proofs/paschfinal.mm#L147) (A7) inside the disk. For A11, a separator for two nonempty sets lies on a segment joining them, hence inside the disk as well.
3. **Why five points?** [`df-trkge`](https://us.metamath.org/mpeuni/df-trkge.html) asks for two endpoints. Excluding every such pair directly avoids defining parallelism and deriving Playfair’s axiom from A10.

## Reviewer's Map & Scope

**Original package.** The reference verifier [`metamath-exe`](sources.json) checked all 400 theorems (116,317 normal RPN proof tokens) against the pinned database. The extension adds no `$a` statements, constants or variables. The [report](evidence/report.json) records the three closed conclusions, their empty mandatory frames and their axiom dependencies.

**Proof sharing.** All 381 theorem statements and mandatory frames from `0b88d88` are preserved, as are the six handoff proofs. The total falls by 1,527 tokens after charging all 19 new lemmas. The 354 proofs reachable from `ppindep` cost 105,286 tokens.

**Why a refutation can be shorter.** For fixed endpoints, the three interval tests imply the three coordinate tests. A contradiction on the coordinate side therefore rules out the proposed endpoints. [`pppull3`](proofs/obstruction.mm) uses each equivalence only in the forward direction. [`ppnex2`](proofs/pointwise.mm) discharges the inner endpoint and then the outer one. [`ppwdual`](proofs/ppsepx.mm) retains both directions where an equivalence is required, keeping the same pair of weights. [`ppaddswap`](proofs/arith.mm) uses each domain premise once.

**Generalization in A4.** [`pprguard`](proofs/classes.mm) first generalizes a membership test. The expensive construction in [`ppma4ext`](proofs/build.mm) then enters once, with no extra distinct-variable condition. Five other calls admit `rgen2` directly. These changes cost 74 extra tokens beyond the 987 saved elsewhere. The final theorem still uses `ax-13`.

**One nondegenerate construction for A4.** In [segment.mm](proofs/segment.mm), `pprchoose` keeps the prescribed start whenever it differs from the specified point. For coincident points it supplies a different start. The endpoint law restores the original interval test while `pprapply` keeps one witness. The unfolded use of `ppbuild` at `ppindep` drops from three to one. Retaining the original interfaces costs 1,444 extra tokens for the A4 change. Factoring twelve repeated derivations in six proofs saves 2,058 tokens, for a net reduction of 614.

**Mathematical review.** Most of the proof establishes neutrality. In particular, [A4](docs/proof.md#a4-constructs-the-extension) constructs an extension inside the bounded disk and [A5](docs/proof.md#a5-recovers-the-same-two-coefficients) recovers the same coefficients from congruences. Each count below includes the named theorem and its distinct project dependencies. The two groups share 3,177 tokens.

| Entry point | RPN tokens | What to check |
|---|---:|---|
| [`ppmodel`](proofs/total.mm#L6-L21) | 92,936 | Membership in `TarskiG` requires A1–A7, A11 and the line condition. A1–A5 use equality of squared normalized Lorentz pairings for hyperbolic congruence. The `dist` value on the diagonal is 1. |
| [`ppantistruct`](proofs/klein.mm#L38-L47) | 11,735 | The carrier and affine intervals alone exclude membership in `TarskiGE`. See the [coordinate bound](proofs/arith.mm#L114-L122) and the [missing endpoints](proofs/obstruction.mm#L89-L97). |

If you accept the `ppmodel` interface, the 11,735 tokens for `ppantistruct` cover the [entire A10 obstruction](docs/proof.md#five-points-and-a-missing-chord). Finally, check that [`ppkleing`](proofs/total.mm#L50) and [`ppkleinnot`](proofs/klein.mm#L67) describe the same structure when [`ppkleinmem`](proofs/total.mm#L125) combines them.

| Documentation | English | 简体中文 |
|---|---|---|
| Dimension axioms and model separation | [Dimension two](variants/dimension-two/README.md) | [二维证明](variants/dimension-two/README.zh-CN.md) |
| Geometry and theorem map | [Proof guide](docs/proof.md) | [证明导读](docs/proof.zh-CN.md) |
| ProofScaffold and verification | [Collaboration and replay](docs/collaboration.md) | [协作与重放](docs/collaboration.zh-CN.md) |

## ProofScaffold package

This installs the 400-proof distribution. The [seven-proof application](variants/README.md) has the same package name and a different payload digest. Use separate `SKFD_PATH` directories. The Riemann mapping package pins the full distribution for `ppf1fd`.

This native proof package imports the pinned `setmm` foundation. Its 400 theorems include `ppindep` and [`ppf1fd`](proofs/compat.mm), a deduction that an injection is a function. The [Riemann mapping package](https://github.com/epistemic-frontier/riemann-mapping-theorem) uses the latter in four proofs. The geometry package has no reverse dependency.

Use ProofScaffold 0.3.1 with the [pinned database](sources.json) saved as `../set.mm`. Run from this checkout using a fresh proof path.

```sh
export SKFD_PATH="$PWD/.skfd-packages"
skfd install ../set.mm --name setmm --foundation
python3 tools/package.py
skfd install .
skfd lint parallel-postulate
skfd lint --review --json parallel-postulate
skfd format --check .
skfd verify parallel-postulate --level 1 --compressed
skfd index build parallel-postulate
```

The wheel includes `skfd-lint.toml` when present. Its rules advise downstream packages during `lint --review`. Adding or changing this file changes the payload hash, so consumers must update their pins. This branch uses [a demonstration rule](skfd-lint.toml) to trace calls to `ppf1fd` in the Riemann mapping package. **`ppf1fd` remains supported.**

The [A9 replay](variants/dimension-two/link.py) uses the [original package manifest](variants/dimension-two/parallel-postulate.toml) pinned to ProofScaffold 0.1.0. It checks the same proof files against the archived hashes.

[pyproject.toml](pyproject.toml) declares the [entry](package.mm), direct imports and expected payload hashes. `uv build` also produces a wheel for `skfd install`. The entry follows the 61 modules in `proofs/order`. This build checks 49,018 theorems including the 48,618 upstream proofs. Run `python3 tools/package.py --write` to regenerate the package sources after reviewing a change. Keep the archived sources and evidence for the original replay unchanged.

## Replay the original package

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

## Replay the dimension axioms

After `bash tools/replay.sh`, set `CAYLEY` to the root of the [pinned Cayley checkout](https://github.com/epistemic-frontier/hyperbolic-cayley-model/tree/112ef47815fa313dfb0d7736d72896fa83c57c2d). From the repository root, check the direct proof of `pp2indep` with Metamath C.

```sh
python3 variants/dimension-two/check.py build/deps/set.mm/set.mm "$CAYLEY" build/metamath --quick
```

The [direct proof](variants/dimension-two/evidence/direct.json) adds 11 Cayley lemmas and 37 proofs to the original 400. It verifies 49,066 proofs in total, or 31,792 before user mathboxes. The [positive-ray proof](variants/dimension-two/evidence/ray.json) uses the full Cayley package and verifies 49,203 proofs in a separate database. Both full builds pass ProofScaffold’s `mmverify` and Metamath C with no new axioms. See the [ProofScaffold commands](variants/dimension-two/README.md#reproduce-from-source) for both builds, regeneration, and the compressed link.

## Compressed replay of the original package

Run `bash tools/replay.sh --compressed` from the repository root. This first repeats the original audit, then fetches a separate [pinned](sources.json) ProofScaffold 0.1.0 checkout. The [encoder](tools/compress.py) changes only the text between `$=` and `$.` in project proofs. It decodes the result and matches every ordered RPN label for all 400 statements. The original proof files and verification records remain the source of truth.

| Project extension | Original | Compressed |
|---|---:|---:|
| Bytes including declarations, comments and the leading newline | 744,087 | 337,849 |
| Stored operations including saves and recalls | 116,317 | 47,915 |

Both `mmverify` and the Metamath C program verify `build/parallel.compressed.mm`. To assemble it independently, append `build/parallel.extension.mm` directly to the pinned `set.mm` without inserting any separator. The same extension also passes both verifiers on the pre-mathbox prefix in `build/main-only.compressed.mm` (31,744 proofs). See the [locked hashes and totals](evidence/compression.json) and the generated `build/compression-by-label.json` for individual costs.

## Mathematical sources

Two versioned preprints by Mingli Yuan motivate this construction. Their Hexagon records disclose the contributions to the mathematics and exposition.

- [Hexagon 2612.01755v1](https://hexagonmath.org/2612.01755v1) · Five points and the parallel postulate: an algebraic proof of independence in Tarski geometry
- [Hexagon 2612.01745v1](https://hexagonmath.org/2612.01745v1) · The Cayley model of arithmetic expression geometry: cyclic readings and integral hyperbolic coordinates

The first manuscript specifies the Tarski construction and the second supplies the Cayley background of the five-point choice. The proof uses the real disk and verifies the chosen coordinates directly. The authorship and verification records here describe this local formalization. The preprint records do not establish upstream acceptance of the formalization or peer review.
