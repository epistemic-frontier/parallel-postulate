# How five points refute the parallel postulate

**English** · [简体中文](proof.zh-CN.md) · [Project overview](../README.md)

## The claim

[The target proposed in set.mm #787](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392) asks for a single structure $G$ that belongs to $\mathrm{TarskiG}$ and lies outside $\mathrm{TarskiGE}$. Start with the last two statements in [total.mm](../proofs/total.mm).

```text
ppnegative  |- ( TarskiG \ TarskiGE ) =/= (/)
ppindep     |- ( ( TarskiG i^i TarskiGE ) =/= (/) /\ ( TarskiG \ TarskiGE ) =/= (/) )
```

The left conjunct of `ppindep` comes from [ppflatne](../proofs/flat.mm), which specializes `eengtrkg` and `eengtrkge` to the same Euclidean plane ``( EEG ` 2 )``. For the right conjunct, `ppkleinmem` exhibits an element of the difference and `ne0ii` proves that the difference is nonempty. The three final statements have no mandatory hypotheses, variables or disjoint-variable conditions.

The definition `df-trkg` requires A1 through A7, A11 and a line component compatible with betweenness. A2 follows from transitivity of equality. The Euclidean axiom A10 is the property defined by `df-trkge`. Dimension is treated separately in `df-trkgld`. These two models give semantic independence relative to the neutral theory defined this way. The formalization does not encode a separate proof calculus or a general soundness theorem.

## Five points and a missing chord

Multiply both coordinates in the paper's unit disk by three. Take

$$
P=\{p\in\mathbb R^2:p_1^2+p_2^2<9\},\qquad
X=(-2,-2),\quad Y=(2,-2),\quad Z=(-2,2),\quad U=(0,0),\quad V=(2,2).
$$

Each corner has squared norm $8<9$. A point in $[p,q]$ has the form $sp+tq$ with $s,t\geq0$ and $s+t=1$. Both coordinates use the same weights. The diagonals have common midpoint $U$, and $X\ne U$. These facts give the premise of A10.

A10 would supply $A,B\in P$ with $Y\in[X,A]$, $Z\in[X,B]$ and $V\in[A,B]$. The first two conditions force $A=(a,-2)$ and $B=(-2,b)$. Indeed, the weight on $A$ cannot vanish since $Y\ne X$. Comparing second coordinates then determines the second coordinate of $A$. The same argument with the coordinates exchanged fixes the first coordinate of $B$.

The last condition would give nonnegative weights $s+t=1$ with

$$
2=sa-2t\leq 3s,\qquad 2=-2s+tb\leq 3t.
$$

Adding gives $4\leq3$. These weak bounds work even when a weight vanishes. Only coordinate bounds enter this obstruction. The choice of distance will matter in verifying the neutral axioms.

The diagonal facts are `ppmid1` and `ppmid2`. The steps `ppsepno`, `ppcross` and `ppfailclosed` rule out all possible endpoints. The inference `ppnegax` and the concrete [ppkleinnot](../proofs/klein.mm) connect this calculation to the exact quantifiers of A10.

## How an open bounded disk accommodates every segment

For the congruence relation set

$$
N(p,q)=9-p\cdot q,\qquad h_p=\sqrt{N(p,p)},\qquad
D(p,q)=\frac{N(p,q)^2}{N(p,p)N(q,q)},\qquad m(p,q)=\sqrt{D(p,q)}.
$$

The `dist` component stores $D$ with $D(p,p)=1$. The axioms compare values for equality. In the paper's notation $D(p,q)=1+M_1(p/3,q/3)$, so both tests give exactly the same congruences. This change of coordinates explains the relation to the paper. The machine proof starts directly with the radius-three disk.

The identity $2N(p,q)=h_p^2+h_q^2+\|p-q\|^2$ gives positivity. The real square inequalities then yield $m(p,q)\geq1$ with equality exactly when $p=q$. This supplies A3 and fixes the square-root choices below.

### A4 constructs the extension

For $X\ne Y$ and a segment $FG$ to copy, put

$$
R=m(X,Y)>1,\quad S=m(F,G)\geq1,\quad
\beta=\sqrt{\frac{S^2-1}{R^2-1}},\qquad \alpha=S+R\beta.
$$

Set $C=\alpha/h_Y$, $E=\beta/h_X$, $W=C-E$ and $L=CY-EX$. The identity $\alpha^2-2\alpha\beta R+\beta^2=1$ gives

$$
9W^2-\|L\|^2=1.
$$

Thus $W\ne0$. Define $Z=L/W$. Since $9-\|Z\|^2=1/W^2>0$, we have $Z\in P$. Only now use $W N(Y,Z)=S h_Y>0$ to deduce $W>0$. It follows that $D(Y,Z)=D(F,G)$ and

$$
Y=\frac{E}{C}X+\frac{W}{C}Z.
$$

The weights are nonnegative and sum to one, so $Y\in[X,Z]$. This includes the case $F=G$, where $\beta=0$. If $X=Y$, choose an auxiliary start distinct from $Y$ among the centre and a fixed corner. After copying the length, endpoint membership gives the required betweenness with the original start.

Relevant labels include `ppjunit`, `ppprojmem`, `ppprojpos`, `ppprojdist`, `ppbuilditv`, `ppbuild`, `ppma4safe` and `ppma4`.

In `ppma4`, `pprchoose` supplies $w\in P$ with $w\ne Y$ and $X=Y\lor w=X$. Specializing via `pprstart` gives one nondegenerate construction with $Y\in[w,Z]$ and the length equation. Eliminate $w$ via `pprapply`. The same $Z$ satisfies both $X=Y\lor Y\in[X,Z]$ and the length equation. If $X=Y$, `ppma4endpoint` proves $Y\in[Y,Z]$ directly. The earlier case proof `ppma4deg` is still available separately.

### A5 recovers the same two coefficients

Suppose $X\ne Y$ and $Y=\sigma X+\tau Z$ with $\sigma,\tau\geq0$ and $\sigma+\tau=1$. Then $\tau>0$. For any fourth point $U$, the affine relation gives

$$
m(Z,U)=a\,m(Y,U)-b\,m(X,U),\qquad
a=\frac{h_Y}{\tau h_Z},\qquad b=\frac{\sigma h_X}{\tau h_Z}.
$$

This time let $R=m(X,Y)$ and $S=m(Y,Z)$. Pairing in turn with $U=Y,X,Z$ yields $S=a-bR$, $m(X,Z)=aR-b$ and $1=aS-b\,m(X,Z)$. Eliminating $a$ gives $b^2(R^2-1)=S^2-1$. Since $b\geq0$, necessarily $b=\beta$ and $a=\alpha$.

Consequently $D(Z,U)$ is determined by the four values $D(X,Y),D(Y,Z),D(Y,U),D(X,U)$. The two configurations in A5 agree on all four inputs and therefore agree on the fifth value. The identity axiom `ppma3` ensures that the first two points of the second configuration are distinct as well.

This is where the three-coordinate extension formula of the paper does double duty. See `ppchain` in [chain.mm](../proofs/chain.mm), `ppma5eval` in [calculation.mm](../proofs/calculation.mm), the elimination of interval weights in [safe5.mm](../proofs/safe5.mm), and `ppma5` in [comparison.mm](../proofs/comparison.mm).

## Order, continuity and the structure

| Condition | Proof labels | Argument |
|---|---|---|
| A1, A2, A3 | `ppma1`, `ppma3` | Symmetry, equality and the characterization of the diagonal |
| A4, A5 | `ppma4`, `ppma5` | Construct an extension and recover its coefficients from any valid extension |
| A6 | `ppid6all`, `ppid6closed` | An interval with identical endpoints is a singleton |
| A7 | `ppasch7all`, `ppasch7closed` | The library theorem `axpaschlem` supplies parameters and `ppdiskcvxd` keeps the intersection inside the disk |
| A11 | `ppfima`, `ppctmap2i`, `ppdcont`, `ppdcont0` | An injection maps each disk segment onto its entire Euclidean segment, transferring continuity for arbitrary subsets |
| Lines | `ppmline`, `ppmraw` | For distinct endpoints use the disjunction of the three betweenness orders required by `df-trkg` |
| Failure of A10 | `ppkleinnot` | The marked five points exclude every pair of extended endpoints |
| Additional A8 | [ppkleinld](../proofs/dim.mm) | The three corners $X,Y,V$ are noncollinear, giving dimension at least two |

For continuity the ambient separator must lie in the image. When both subsets are nonempty, choose an endpoint from each and use the entire segment between them. When one subset is empty, the conclusion is vacuous for any point in the image. The anchor supplied by the premise suffices. A conditional expression covers both cases. The transport uses the injection and the intervals, so it transfers continuity without assuming the Euclidean axiom for the disk.

The three essential hypotheses of `ppmodel` specify the carrier, congruence test and intervals. The theorem `ppkleing` substitutes their expressions and discharges all three by reflexivity. The replay compares the structure token for token in `ppkleing`, `ppkleinnot`, `ppkleinmem` and `ppkleinld`. The conditional helper `ppmdiff` is distinct from the closed theorem `ppnegative`.

## Scope

A11 quantifies over power sets, so it includes every subset. The [two-dimensional application](../variants/dimension-two/README.md) proves A8 and A9 for both structures and concludes with `pp2indep`. Equality of the entire atomic diagrams on the marked points, the sharp threshold for general parameters, the integral orbit and the general ordered-field results remain outside this formalization. The two manuscripts and their reserved identifiers are listed in the [README](../README.md).
