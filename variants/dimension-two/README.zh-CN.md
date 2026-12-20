# 平行公设在二维中性几何中的模型分离

[English](README.md) · [固定版本](lock.json) · [核验报告](evidence/) · [闭合定理 `pp2indep`](separation.mm#L231)

**两个原有模型都满足 A8、A9。** 把中性几何限定在二维，欧氏平面仍满足 A10，半径为三的 Klein 开圆盘仍违反 A10。两个模型都保留了对所有子集量化的连续性 A11。下文中的“独立性”指这两个模型给出的语义独立性。

| 固定的结构 | 中性几何 | A8 | A9 | 两条维数条件同时成立 | A10 |
|---|---|---|---|---|---|
| `EEG(2)` | `ppflatg` | `ppflatld` | `ppflatud` | `ppflat2` | `ppflatge`，成立 |
| 半径三的 Klein 开圆盘 | `ppkleing` | `ppkleinld` | `ppkleinud` | `ppklein2` | `ppkleinnot`，不成立 |

## 1　确切命题

依据固定的 [set.mm 4117c0c](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm#L439192-L439268)，`df-trkg` 把 A1 至 A7、A11 及与介于关系相容的直线分量纳入 `TarskiG`。其中 A2 由相等的传递性实现。`df-trkge` 另列 A10，`df-trkgld` 定义维数关系。记

$$
L_n=\{G\mid G\ \mathrm{TarskiGDim}{\ge}\ n\},\qquad
\mathcal N_2=(\mathrm{TarskiG}\cap L_2)\setminus L_3 .
$$

这里的记号只缩写类表达式。实际证明用逆关系对单点集取像表示 $L_n$，没有引入新定义。`pp2dim` 用 `elrelimasn` 和 `brcnv` 完成这一步。`pp2indep` 的结论为

$$
(\mathcal N_2\cap\mathrm{TarskiGE}\ne\varnothing)
\ \land\
(\mathcal N_2\setminus\mathrm{TarskiGE}\ne\varnothing).
$$

这条定理没有强制变量、前提或互异条件。它不涉及对象语言公式编码、证明谓词或一般可靠性定理。若某个演算对这类模型可靠，则它既不能从这些中性公理推出 A10，也不能推出 A10 的否定。这一步属于外部的元数学推论。

令 $P=\mathrm{Base}(G)$，$D=\mathrm{dist}(G)$，$I=\mathrm{Itv}(G)$，并记

$$
C(X,Y,Z)\iff Z\in I(X,Y)\lor X\in I(Z,Y)\lor Y\in I(X,Z).
$$

[`istrkg2ld`、`istrkg3ld`](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm#L439413-L439453) 在给定三个分量等式且 $G$ 属于某个类时，分别给出如下等价式。所有点的量词都限制在 $P$ 内。

$$
\begin{aligned}
G\in L_2 &\iff \exists X,Y,Z\;\neg C(X,Y,Z),\\
G\in L_3 &\iff \exists U,V\;\bigl[U\ne V\ \land\ \exists X,Y,Z\;
  (E_{U,V}(X,Y,Z)\land\neg C(X,Y,Z))\bigr],
\end{aligned}
$$

其中 $E_{U,V}$ 是 $D(U,W)=D(V,W)$ 对 $W=X,Y,Z$ 的三个等式的合取。A9 要证 $G\notin L_3$。上游的 [`axtgupdim2`](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm#L439765-L439790) 已把这项上界写在前提中。

本次补入的 `pp2upper` 从五点命题推回维数上界。两个模型先证明五点全称命题，以 $D(W,U)=D(W,V)$ 为等距条件。假设有 `istrkg3ld` 的见证，用 `tgcgrcomlr` 同时反转每个等式两边的线段，再用全称命题得到 $C$，与 $\neg C$ 矛盾。`ralnex3` 排除三点见证，`ralnex2` 排除两基点见证。这个步骤只要求两基点相异。

## 2　把 Cayley 距离化为直线方程

令 $K=\{X\in\mathbb R^2:\|X\|^2<9\}$，令 $h_X=\sqrt{9-\|X\|^2}$。时间坐标取三时，Lorentz 配对为 $9-X\cdot U$。原模型用下式判断线段全等，两个读数相等就表示线段全等。

$$
D(X,U)=\frac{(9-X\cdot U)^2}{h_X^2 h_U^2}.
$$

对角值是 1。整个论证只用全等判据。首先 $h_X,h_U>0$。又由

$$
2(9-X\cdot U)=h_X^2+h_U^2+\|X-U\|^2>0
$$

知分子平方前的量严格为正。因此 `ppdiskmixpos`、`pplifthpos` 和 `ppliftquot` 所给的正平方根可以直接用于等距式。设 $S=h_U,\ T=h_V$，则

$$
\begin{aligned}
D(X,U)=D(X,V)
&\iff \frac{9-X\cdot U}{h_X S}=\frac{9-X\cdot V}{h_X T}\\
&\iff T(9-X\cdot U)=S(9-X\cdot V)\\
&\iff X\cdot(TU-SV)=9(T-S).
\end{aligned}
$$

每一步可逆，机检只需从上往下。`pp2ksqrt` 调用 `pp2cross` 消去公共因子，`pp2weight` 把比例移入空间坐标，`pp2klaw` 调用 Cayley 的 `hclinear`，`pp2kline` 得到最后一式。三个测试点共享法向量和常数项，式中只剩 $X$ 可变。

**非退化性。** 若 $TU-SV=0$，把任意一个已给出的等距点代入，得到 $9(T-S)=0$，故 $T=S$。因 $S>0$，两坐标分别相消给出 $U=V$，矛盾。`pp2kheight`、`pp2kcancel`、`pp2kzero`、`pp2knz` 和 `pp2knormal` 把这段论证分开验证。若没有等距点，A9 的前件自然不成立。若 $S=T$，方程仍有非零法向量，直线经过原点。边界 $\|X\|=3$ 不属于载体，证明也不需要把等距线延长到边界。

## 3　欧氏侧的两条维数公理

**A8。** 在普通坐标中可取 $(0,0),(1,0),(0,1)$。形式证明用上游已证的 `axlowdim2` 在 $N=2$ 处给出三个非共线点。它的结论使用 `Btwn`。`ppflatld` 用 `ebtwntg` 把它转换为原结构的区间成员关系，用 `tgbtwncomb` 交换两个区间的端点，再调整析取顺序并由 `istrkg2ld` 收束。该步骤不调用用户数学箱的 `btwncom`。

**A9。** 固定库中一般的 `axupdim` 仍处于注释区。`pp2cgr` 从 `ecgrtg` 和 `brcgr` 出发，`pp2sum` 用 `fz12pr`、`sumpr` 逐项计算下标集 $\{1,2\}$ 上的和。写 $X=(x,y), U=(a,b), V=(c,d)$，等距给出

$$
(x-a)^2+(y-b)^2=(x-c)^2+(y-d)^2.
$$

`pp2sq`、`pp2expand` 在两边分出 $x^2+y^2$，`pp2polar` 消去公共项，仅除以常数 2。`pp2bisect` 得到

$$
x(a-c)+y(b-d)=\frac{(a^2+b^2)-(c^2+d^2)}{2}.
$$

若法向量为零，两个函数在其全部定义域 $\{1,2\}$ 上取值相同。`ppeeeq` 给出 $U=V$，所以 `pp2normal` 排除了零法向量。

## 4　从同一直线到同一对权重

两个模型都归结到 $g x+h y=\ell$，且 $g\ne0$ 或 $h\ne0$。以 $h\ne0$ 为例，按第一坐标排序为 $x_0\le x_1\le x_2$。若 $x_0<x_2$，取

$$
s=\frac{x_2-x_1}{x_2-x_0},\qquad
t=\frac{x_1-x_0}{x_2-x_0}.
$$

于是 $s,t\ge0,\ s+t=1$ 且 $s x_0+t x_2=x_1$。三个直线方程相减给出 $h(s y_0+t y_2-y_1)=0$。因 $h\ne0$，同一对权重也恢复第二坐标。若 $x_0=x_2$，三个第一坐标相等，直线方程迫使第二坐标也相等，取 $(s,t)=(1,0)$。恰有两点重合时允许权重为零。若仅知 $g\ne0$，先按第二坐标排序，交换坐标完成同一推导。整个构造覆盖水平线和竖直线。

[Cayley 的仿射次序证明](https://github.com/epistemic-frontier/hyperbolic-cayley-model/blob/112ef47815fa313dfb0d7736d72896fa83c57c2d/proofs/affine-order.mm) 用 `hcproper` 和 `hccoincident` 分开处理两种分母，`hcplane` 按三种介于次序输出析取。`pp2col` 用 `ppbt2w` 还原欧氏区间，`pp2kcol` 用 `pp2kitv`、`ppitv` 还原盘内区间。形式化时先在纯点集前提下读取区间，再引入全等式，避免距离和区间共用哑变量时违反互异条件。

例如盘内取 $U=(0,0),V=(9/5,0)$，则 $S=3,T=12/5$，等距线为 $x=1$。取 $X=(1,-2),Y=(1,2),Z=(1,1)$，可得 $Z=\frac14 X+\frac34 Y$。欧氏度量下同一对基点的等距线为 $x=9/10$。两种几何共享从直线恢复介于次序的证明，各自的平分线方程不同。

## 5　把 A10 留在维数恰为二的类中

圆盘的 A8 沿用 `ppkleinld` 的三个角点 $(-2,-2),(2,-2),(2,2)$。欧氏正例在同一个 `EEG(2)` 上已有 `eengtrkg`、`eengtrkge`。反例仍取原来两条对角线相交于原点的五点构形。A10 要求的两端点必为 $(a,-2)$、$(-2,b)$，且 $(2,2)$ 介于二者之间。由 $a,b<3$，相同的非负权重给出 $2=sa-2t\le3s$ 和 $2=-2s+tb\le3t$，合计 $4\le3(s+t)=3$，矛盾。

`pp2flatne` 与 `pp2kleinne` 分别用同一结构的中性、维数和 A10 判断得到两个非空结论。验证脚本逐令牌比较圆盘结构项，涵盖载体、全等判据、区间和 `LineG`。它也核对欧氏结构、闭合终点和实际调用，排除对 `axtgupdim2`、`axupdim` 及旧终点 `ppindep` 的依赖。

## 6　重放与证据边界

| 路线 | 在基础库上添加的证明 | 全库验证 | 用户数学箱之前 |
|---|---:|---:|---:|
| 直接坐标证明 | 原项目 400 ＋ Cayley 11 ＋ 新增 37 | 49,066 | 31,792 |
| 经正射线输送 | Cayley 554 ＋ 既有应用 7 ＋ 新增 24 | 49,203 | 只在完整库重放 |

两路均通过 ProofScaffold 的 `mmverify` 和独立编译的 Metamath C。直接路线还在移除全部用户数学箱的前缀上通过 Metamath C。全库有 3,090 项公理、定义和语法声明，前缀有 1,865 项。扩展没有新增 `$a`。两条路线共享欧氏、量词及最后合取步骤。第二条路线用 `hckleinupper` 代替直接的盘内推导，两路共有的 24 条定理的结论、前提及互异条件一致。完整 Cayley 包会使用用户数学箱中的引理，例如 `rpex`。不得把两套同名证明直接拼接。

- `ProofSession` 接受直接路线的 37 条和射线路线的 24 条证明，逐条截去最后一步后全部拒绝。四项额外负对照分别修改两个模型的基点不等式、把欧氏上界改错、把负例替换为正例，Metamath C 均在目标处拒绝。
- `Witness` 用精确有理数检查六组等距输入和一组不共线对照。测试只读取两坐标共用权重的结果。一般性来自 `hcplane` 及其调用。
- 直接路线的新增源码共 24,915 个普通 RPN 标签。ProofScaffold 0.2.1 搜索见证替换与共享子证明，最终没有替换见证，抽取 16 条共享引理后为 22,936 步。按该工具统计的逻辑步骤从 717 增至 747，故保留原稿为审读入口。优化稿也通过两个验证器。此处没有最优性主张。

[`author.py`](author.py) 读取 ProofScaffold 核验过的断言，按类型匹配前提，计算代换所需的互异条件，生成四个普通 RPN 证明模块。生成阶段可读取完整 Cayley 库。验证阶段分别按两套依赖重放，直接路线只导入其中的 11 条引理。

## 从源码重放

从仓库根目录运行。使用 Python 3.11 或更高版本，按 [lock.json](lock.json) 选定源码。将 `SETMM` 设为基础库文件，`CAYLEY` 设为 Cayley 仓库根目录，`MM` 指向编译好的 Metamath C 程序。`PS21` 和 `PS10` 分别指向 ProofScaffold 0.2.1 和 0.1.0 源码根目录的绝对路径。建议在干净的 Python 环境中按顺序运行，以免误用已安装的其他版本。0.1.0 链接器给 Python 验证器的时限是 60 秒，与全库重放并行时可能超时。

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

`--quick` 只运行 Metamath C。去掉它会加做 ProofScaffold 重放、依赖审计和截短对照，直接路线还会检查四项有意改错的证明。`link.py` 按原包固定的 0.1.0 版本执行安装和压缩链接。输出在 `build/dimension-two/` 下，可与[核验报告](evidence/)对照。

研究方向、原有五点构形与 Cayley 几何工作由苑明理提出和指导。OpenAI Codex 协助完成本次推导、形式证明、代码、文档和复核。独立验证指不同程序的机械检查，尚无新增的人类独立审稿记录。
