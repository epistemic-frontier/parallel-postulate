# Model separation in dimension two

[简体中文与完整数学推导](README.zh-CN.md) · [Version pins](lock.json) · [Replay reports](evidence/)

The closed assertion `pp2indep` exhibits a model of A10 and a countermodel of A10 in the same class of two-dimensional neutral geometries. Write $L_n$ for the class of structures satisfying `TarskiGDim>=` at $n$. The class used here is

$$
\mathcal N_2=(\mathrm{TarskiG}\cap L_2)\setminus L_3.
$$

The theorem asserts that both $\mathcal N_2\cap\mathrm{TarskiGE}$ and $\mathcal N_2\setminus\mathrm{TarskiGE}$ are nonempty. The formal expression uses images of singleton classes under the converse of the dimension relation. There are no new definitions or axioms. The result is semantic. The power-set continuity clause of `df-trkg` is retained. No object calculus or proof predicate is encoded.

| Structure | A8 | A9 | In the planar class | A10 |
|---|---|---|---|---|
| `EEG(2)` | `ppflatld` | `ppflatud` | `ppflat2` | `ppflatge` |
| Radius-three Klein disk | `ppkleinld` | `ppkleinud` | `ppklein2` | `ppkleinnot` |

## How the upper bound follows

By `istrkg3ld`, a witness for dimension at least three consists of distinct sites $U,V$ and three noncollinear points each equidistant from the two sites. The bridge `pp2upper` reverses the segments in those equalities and rules out such witnesses by the five-point law. The dependency check excludes `axtgupdim2`, whose premises already contain the upper bound.

For the disk put $h_X=\sqrt{9-\|X\|^2}$, $S=h_U$ and $T=h_V$. Both $h_X$ and $9-X\cdot U$ are strictly positive on the open disk. Taking positive square roots in the equality of the two squared Cayley readings and clearing denominators gives

$$
X\cdot(TU-SV)=9(T-S).
$$

If the normal vanished, any one of the three points would give $T=S$, whence $U=V$ by positivity. For the plane, expanding the two-coordinate sum of squares gives $X\cdot(U-V)=(\|U\|^2-\|V\|^2)/2$. Equality of the two coordinates determines a function on $\{1,2\}$, so this normal is nonzero as well.

In either case `hcplane` orders the points using a coordinate on the line. One pair of nonnegative coefficients reconstructs the middle point in both coordinates. The vertical, horizontal and coincident cases include the possibility of zero weights. The interval lemmas then give exactly the disjunction required by the original structures.

## Reproduce from source

Use Python 3.11 or later and the snapshots in [lock.json](lock.json). From the repository root set `SETMM` to the file, `CAYLEY` to the Cayley checkout and `MM` to the compiled Metamath executable. Set `PS21` and `PS10` to the absolute checkout roots of ProofScaffold 0.2.1 and 0.1.0 respectively. Use clean Python environments to avoid resolving a different installed distribution. Run the commands in sequence. The 0.1.0 linker gives its Python verifier 60 seconds, so a concurrent full replay can cause a timeout.

```sh
v=variants/dimension-two
python3 "$v/check.py" "$SETMM" "$CAYLEY" "$MM" --quick
PYTHONPATH="$PS21/src" python3 "$v/author.py" "$SETMM" "$CAYLEY"
PYTHONPATH="$PS21/src" python3 "$v/check.py" "$SETMM" "$CAYLEY" "$MM"
PYTHONPATH="$PS21/src" python3 "$v/check.py" "$SETMM" "$CAYLEY" "$MM" --route ray
PYTHONPATH="$PS10/src" python3 "$v/link.py" "$SETMM" "$CAYLEY" "$MM"
db=build/dimension-two/direct/full.mm
PYTHONPATH="$PS21/src" python3 "$v/witnesses.py" "$db"
PYTHONPATH="$PS21/src" python3 "$v/optimization.py" "$db" "$MM"
```

The quick check runs C Metamath. Full checks also run ProofScaffold's `mmverify`, check the exact model terms and dependencies, and replay every new proof in `ProofSession` with a truncated control. The direct run also alters four separate claims or assumptions and requires C to reject the associated proofs. Reports appear under `build/dimension-two`. The [generator](author.py) uses verified assertion frames, builds typed substitutions and computes the required disjointness conditions. It writes all four proof modules under the build directory and compares the resulting bytes with the sources. The [lock](lock.json) records the source commits and the unit digests.

| Build | Above the foundation | Full database | Before user mathboxes |
|---|---:|---:|---:|
| [Direct](evidence/direct.json) | 400 + 11 + 37 | 49,066 | 31,792 |
| [Positive ray](evidence/ray.json) | 554 + 7 + 24 | 49,203 | Full database only |

The direct build uses [common.mm](common.mm), [klein.mm](klein.mm) and [separation.mm](separation.mm) in order. The affine import takes all ten assertions of `affine-order.mm` and the first local block of `bisectors.mm` verbatim from the Cayley repository. The [compressed link](evidence/linked.json) uses the original 400-proof package under its declared ProofScaffold version. Its unit `pp-dimension-two` has an independent entry point. The full Cayley build instead uses [ray.mm](ray.mm) to specialize `hckleinupper`, together with the seven-proof application. The two builds have 24 identical theorem contracts and share labels. Load them separately.

The [rational cases](evidence/witnesses.json) are regression tests. The [size experiment](evidence/optimization.json) extracts 16 shared lemmas, reducing the new direct RPN stream from 24,915 to 22,936 steps. The logical step count rises from 717 to 747. The primary sources therefore keep the original derivations. No witness substitution was selected.

Mingli Yuan proposed the research direction and the five-point construction. OpenAI Codex assisted with the derivations, proof scripts, replay and documentation. See the [contribution record](../../docs/AI_ATTRIBUTION.md).
