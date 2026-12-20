# 五点怎样给出平行公设的反模型

[English](proof.md) · **简体中文** · [项目首页](../README.zh-CN.md)

## 结论与读法

[讨论 #787 中给出的目标](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392) 是在 `set.mm` 中找到同一个结构 $G$，满足 $G\in\mathrm{TarskiG}$ 且 $G\notin\mathrm{TarskiGE}$。读者可以从 [total.mm](../proofs/total.mm) 最后两条定理读起。

```text
ppnegative  |- ( TarskiG \ TarskiGE ) =/= (/)
ppindep     |- ( ( TarskiG i^i TarskiGE ) =/= (/) /\ ( TarskiG \ TarskiGE ) =/= (/) )
```

`ppindep` 左半边来自 [flat.mm](../proofs/flat.mm) 的 `ppflatne`。它把 `eengtrkg` 和 `eengtrkge` 同时取在二维欧氏模型 ``( EEG ` 2 )`` 上。右半边由 `ppkleinmem` 给出具体见证，再用 `ne0ii` 得到差类非空。两边都没有强制假设、变量或互异条件。

`df-trkg` 要求 A1 至 A7、A11，以及一个与介于关系相容的直线分量。A2 已体现在等号的传递性中。`df-trkge` 另列 A10。`df-trkgld` 处理维数。这里证明了上述类的模型分离，因而在通常的模型论意义下得到相对于这组中性公理的独立性。没有在 Metamath 内另行编码对象理论的推导关系或一般可靠性定理。

## 五点与缺失的弦

把论文单位盘里的点同时乘以三，取

$$
P=\{p\in\mathbb R^2:p_1^2+p_2^2<9\},\qquad
X=(-2,-2),\quad Y=(2,-2),\quad Z=(-2,2),\quad U=(0,0),\quad V=(2,2).
$$

每个角点的平方范数为 $8<9$。区间 $[p,q]$ 中的点为 $sp+tq$，其中 $s,t\geq0$ 且 $s+t=1$。用相同的两个权重分别计算两坐标。两条对角线的中点都是 $U$，而 $X\ne U$，所以 A10 的前件成立。

A10 要求存在 $A,B\in P$ 使得 $Y\in[X,A]$、$Z\in[X,B]$、$V\in[A,B]$。前两式迫使 $A=(a,-2)$、$B=(-2,b)$。理由是产生 $Y$ 的第二个权重不为零，否则 $Y=X$，再比较第二坐标即可。另一条射线交换坐标同理。

若第三式成立，则对某对非负权重 $s+t=1$，

$$
2=sa-2t\leq 3s,\qquad 2=-2s+tb\leq 3t.
$$

两式相加给出 $4\leq3$。形式证明使用这个较松的界，因此也覆盖某个权重等于零的情形。此处只需盘的坐标界，完全不涉及距离。`ppmid1`、`ppmid2` 给出前件中的区间事实，`ppsepno`、`ppcross`、`ppfailclosed` 排除存在量词，`ppnegax` 和 [ppkleinnot](../proofs/klein.mm) 接到上游 A10 的原始表述。

## 为何有界圆盘仍能任意复制线段

关键在于把全等交给另一种量。设

$$
N(p,q)=9-p\cdot q,\qquad h_p=\sqrt{N(p,p)},\qquad
D(p,q)=\frac{N(p,q)^2}{N(p,p)N(q,q)},\qquad m(p,q)=\sqrt{D(p,q)}.
$$

结构的 `dist` 槽取 $D$。$D(p,p)=1$，它作为线段全等的判别量使用。论文记号下 $D(p,q)=1+M_1(p/3,q/3)$，两种取值判定相同的全等关系。这里的坐标换算和论文对照是数学说明，机检直接从半径三的实圆盘构造模型。

恒等式 $2N(p,q)=h_p^2+h_q^2+\|p-q\|^2$ 给出正性，配合实数平方不等式得到 $m(p,q)\geq1$，且等号恰在 $p=q$ 时成立。这一步同时支撑 A3 和后续平方根的分支选择。

### A4 的构造

给定 $X\ne Y$ 和欲复制的线段 $FG$，写

$$
R=m(X,Y)>1,\quad S=m(F,G)\geq1,\quad
\beta=\sqrt{\frac{S^2-1}{R^2-1}},\qquad \alpha=S+R\beta.
$$

令 $C=\alpha/h_Y$、$E=\beta/h_X$、$W=C-E$、$L=CY-EX$。用 $\alpha^2-2\alpha\beta R+\beta^2=1$ 得

$$
9W^2-\|L\|^2=1.
$$

故 $W\ne0$，可令 $Z=L/W$，并有 $9-\|Z\|^2=1/W^2>0$。先取得 $Z\in P$，再由 $W N(Y,Z)=S h_Y>0$ 得到 $W>0$。于是 $D(Y,Z)=D(F,G)$，并且

$$
Y=\frac{E}{C}X+\frac{W}{C}Z.
$$

两个权重都非负且和为一，所以 $Y\in[X,Z]$。$F=G$ 时 $\beta=0$ 也成立。若 $X=Y$，从中心和一个角点中选取不同于 $Y$ 的辅助起点，先完成复制，再用端点介于关系消去辅助点。见 `ppjunit`、`ppprojmem`、`ppprojpos`、`ppprojdist`、`ppbuilditv`、`ppbuild`、`ppma4safe` 和 `ppma4`。

在 `ppma4` 中，`pprchoose` 先给出 $w\in P$，满足 $w\ne Y$ 及 $X=Y\lor w=X$。由 `pprstart` 特化后使用一次非退化构造，得到 $Y\in[w,Z]$ 和距离等式。经 `pprapply` 消去 $w$，同一个 $Z$ 满足 $X=Y\lor Y\in[X,Z]$ 和距离等式。若 $X=Y$，`ppma4endpoint` 证明 $Y\in[Y,Z]$。全程没有重新选择 $Z$。原先按圆心与角点分开构造的 `ppma4deg` 仍可独立使用。

### A5 反过来识别同一对系数

设 $X\ne Y$ 且 $Y=\sigma X+\tau Z$，其中 $\sigma,\tau\geq0$、$\sigma+\tau=1$，故 $\tau>0$。对任意第四点 $U$，先用仿射关系导出

$$
m(Z,U)=a\,m(Y,U)-b\,m(X,U),\qquad
a=\frac{h_Y}{\tau h_Z},\qquad b=\frac{\sigma h_X}{\tau h_Z}.
$$

依次代入 $U=Y,X,Z$，便得到 $S=a-bR$、$m(X,Z)=aR-b$ 及 $1=aS-b\,m(X,Z)$，这里 $R=m(X,Y)$、$S=m(Y,Z)$。消去 $a$ 得 $b^2(R^2-1)=S^2-1$。由 $b\geq0$ 确定 $b=\beta$、$a=\alpha$。因此 $D(Z,U)$ 由 $D(X,Y),D(Y,Z),D(Y,U),D(X,U)$ 唯一确定。A5 中两组点有相同的四项输入，故第五项也相同。`ppma3` 保证另一组起点也不重合。

[chain.mm](../proofs/chain.mm) 中的 `ppchain` 和 [calculation.mm](../proofs/calculation.mm) 中的 `ppma5eval` 实现这一步。[safe5.mm](../proofs/safe5.mm) 消去区间权重，[comparison.mm](../proofs/comparison.mm) 的 `ppma5` 给出 A5。这里是论文三坐标延长公式在证明中最直接的用途。

## 介于、连续性与结构

| 条件 | 核验入口 | 证明要点 |
|---|---|---|
| A1、A2、A3 | `ppma1`、`ppma3` | 配对对称，全等由值相等定义，对角值只在重合时取得 |
| A4、A5 | `ppma4`、`ppma5` | 先构造延长点，再从任一合法延长恢复系数 |
| A6 | `ppid6all`、`ppid6closed` | 两端相同的区间只有一个点 |
| A7 | `ppasch7all`、`ppasch7closed` | 上游 `axpaschlem` 提供参数，`ppdiskcvxd` 保证交点仍在开盘中 |
| A11 | `ppfima`、`ppctmap2i`、`ppdcont`、`ppdcont0` | 坐标嵌入把每条盘内区间映满对应的欧氏区间，由此转移任意两子集的连续性 |
| 直线 | `ppmline`、`ppmraw` | 对不同端点取三种介于次序的析取，按 `df-trkg` 构造 `LineG` |
| A10 的否定 | `ppkleinnot` | 同一盘中五个具体点排除所有候选延长点对 |
| 额外的 A8 | [ppkleinld](../proofs/dim.mm) | $X,Y,V$ 不共线，故这个结构的维数下界为二 |

连续性转移中，欧氏连续性给出的分隔点需要落在像集里。若两侧都非空，可取两端点，利用整个闭线段都包含在像集中。若某一侧为空，结论中的全称条件自动成立，可以使用前件给出的锚点。证明以条件表达式同时处理两种情况。把连续性从欧氏结构转移过来只用区间与单射。没有把欧氏平行公设转移到圆盘。

`ppmodel` 的三个 `$e` 指明载体、全等判别量与区间的表达式。`ppkleing` 代入具体表达式，以自反等式消去它们。验证程序逐个令牌比较 `ppkleing`、`ppkleinnot`、`ppkleinmem` 和 `ppkleinld` 的结构项，避免把不同模型的结论拼在一起。`ppmdiff` 是一个有条件的组合引理，最终结论由 `ppnegative` 独立给出。

## 适用范围

此处的 A11 量化于幂集，包含全部子集。[二维应用](../variants/dimension-two/README.zh-CN.md)在原来的两个结构上分别验证 A8 和 A9，得到 `pp2indep`。两种模型在标记五点上整个原子图式的一致性、一般半径的临界不等式、整数轨道和一般有序域均未纳入本次机检。两篇在审稿的题名与保留编号见 [README](../README.zh-CN.md)。
