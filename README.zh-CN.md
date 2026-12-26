# 五点与平行公设

[English](README.md) · **简体中文**

[引用](CITATION.cff) · [署名与来源](AUTHORSHIP_AND_PROVENANCE.md) · [逐项 AI 贡献](docs/AI_ATTRIBUTION.md)

[**`pp2indep`**](variants/dimension-two/separation.mm#L231) 证明了平行公设 A10 在**满足完整连续性的二维中性几何**中的模型论独立性。实数域上的贝尔特拉米–克莱因圆盘中，五个点就能见证 A10 失效。欧氏平面则满足 A10。两个模型都满足维数公理 A8 和 A9。

| 模型 | A8 · 维数下界 | A9 · 维数上界 | A10 · 平行公设 |
|---|---|---|---|
| 欧氏平面 | [`ppflatld`](variants/dimension-two/common.mm#L5) | [`ppflatud`](variants/dimension-two/common.mm#L853) | [成立 · `ppflatge`](proofs/flat.mm#L25) |
| 半径为三的克莱因圆盘 | [`ppkleinld`](proofs/dim.mm#L329) | [`ppkleinud`](variants/dimension-two/klein.mm#L661) | [不成立 · `ppkleinnot`](proofs/klein.mm#L67) |

[固定版本的 `set.mm`](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm) 对 `TarskiG` 的定义不含两条维数公理。[二维应用](variants/dimension-two/README.zh-CN.md)将这个类限制到满足 `TarskiGDim>= 2` 且不满足 `TarskiGDim>= 3` 的结构。闭合定理在这个类中分别给出 A10 的正例和反例。项目没有另行编码形式演算，也没有形式化句法上的不可证性。

**原有结论。** [`ppnegative`](proofs/total.mm#L214) 证明 `⊢ (TarskiG ∖ TarskiGE) ≠ ∅`，[`ppflatne`](proofs/flat.mm#L40) 给出属于 `TarskiG ∩ TarskiGE` 的见证。[`ppindep`](proofs/total.mm#L266) 合并两者，回答了 [set.mm #787 提出的模型分离问题](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392)。原有 400 条证明的完整包、[七条证明的应用包和单文件紧凑证明](variants/README.md)均保留原有接口。[下游测试](variants/consumer/check.mm)用一步引用 `ppindep`。

## 数学要点

**为什么 A9 成立？** 给定相异的两点 $U,V$，到它们等距的点都在同一条直线上。在圆盘中记 $h_X=\sqrt{9-\|X\|^2}$。对 Cayley 全等判据取正平方根，得到[仿射直线方程](variants/dimension-two/klein.mm#L249)

$$
X\cdot(h_V U-h_U V)=9(h_V-h_U).
$$

若法向量为零，代入任一等距点就有 $h_U=h_V>0$，从而 $U=V$，矛盾。在欧氏平面中，[极化恒等式](variants/dimension-two/common.mm#L597)直接给出法向量 $U-V$。两个模型中，任取三个等距点，必有一点介于另两点之间，重合的情形也包括在内。[`pp2upper`](variants/dimension-two/common.mm#L132) 据此排除维数至少为三的见证。

**连续性强于一阶公理模式。** [`df-trkgb`](https://us.metamath.org/mpeuni/df-trkgb.html) 中，A11 的两个集合变元都遍历点集的幂集 `~P p`。这在集合论中表达了完整的二阶戴德金连续性。[塔斯基的一阶连续性公理模式](https://www.corelab.ntua.gr/studygroup/Tarski_ElGeom.pdf)只涉及可定义的点集，因此 A11 蕴含该模式的全部实例。反过来则不成立。实代数数域上的平面满足该模式，但直线上由 $\pi$ 确定的分割没有分隔点。这里的圆盘[满足完整的 A11](proofs/dcont.mm#L26-L27)，A10 仍然失效。

**单凭介于关系即可否定 A10。** [`ppantistruct`](proofs/klein.mm#L38-L47) 对 `dist` 和 `LineG` 都不加限制。在半径为三的开圆盘内，取四个顶点为 $(\pm2,\pm2)$ 的正方形。两条对角线交于原点，满足 A10 的前件。若结论成立，从 $(-2,-2)$ 沿两条邻边延长，可得盘内两点 $A=(a,-2)$ 和 $B=(-2,b)$。连接这两点的线段须经过对角顶点，即 $(2,2)=sA+tB$，其中 $s,t\ge0$ 且 $s+t=1$。由 $a,b<3$ 分别估计两个坐标，再相加便得到矛盾。

$$
2=sa-2t\le 3s,\qquad 2=-2s+tb\le 3t\qquad\Longrightarrow\qquad 4\le 3(s+t)=3.
$$

## 为什么选择这条证明路径？

1. **为什么取实圆盘？** 在单点模型中，A10 的前件不可能成立。在直线上，由点的次序就能得到结论。一旦有两个不同的点，线段构造公理 A4 就允许在端点之外反复复制一条非退化线段。从固定起点得到的区间[逐层嵌套](https://us.metamath.org/mpeuni/tgbtwnexch.html)，且[每次都严格扩大](https://us.metamath.org/mpeuni/tgbtwnswapid.html)，因此有限模型无法给出反例。若非标准坐标域中存在没有分隔点的分割，A11 也无法成立。
2. **为什么选克莱因坐标？** 庞加莱圆盘中的测地线通常是圆弧。克莱因圆盘直接保留[完整的欧氏线段](proofs/seg.mm#L268-L269)。圆盘的凸性保证[帕施公理 A7 所需的交点](proofs/paschfinal.mm#L147)仍在盘内。验证 A11 时，若两个集合都非空，从中各取一点，欧氏平面给出的分隔点必在这两点之间，因而也在盘内。
3. **为什么用五点构型？** [`df-trkge`](https://us.metamath.org/mpeuni/df-trkge.html) 的结论要求存在两个端点。直接排除所有候选端点对，便无需引入平行关系，也省去了从 A10 推导普莱费尔公理的步骤。

## 审阅路线与核验范围

**原包核验。** 参考验证器 [`metamath-exe`](sources.json) 已在固定版本的数据库上核验原包的 400 条定理，共 116,317 个普通逆波兰式（RPN）证明步骤。项目没有新增 `$a` 语句、常量或变量。[核验报告](evidence/report.json) 列出三条最终定理的精确陈述及其依赖的公理。三者都没有强制假设、变量或互异条件。

**证明共享。** 保留 `0b88d88` 的 381 条定理陈述、强制条件及六份交接证明。计入 19 条新引理后，净省 1,527 步。从 `ppindep` 追溯可达 354 条证明，合计 105,286 步。

**反证何以缩短。** 给定一对端点，三项区间条件推出三项坐标条件。坐标条件共同导出矛盾，便可排除这对端点。[`pppull3`](proofs/obstruction.mm) 只取三项等价的正向蕴含。[`ppnex2`](proofs/pointwise.mm) 从内向外排除两层存在量词。确实需要双向等价时，[`ppwdual`](proofs/ppsepx.mm) 分别证明两个方向，每次保留同一对权重。[`ppaddswap`](proofs/arith.mm) 只使用一次各自的定义域前提。

**A4 的全称推广。** [`pprguard`](proofs/classes.mm) 先推广简单的成员条件，再使用一次 [`ppma4ext`](proofs/build.mm) 中的几何构造，无需对两个点另加变量互异条件。另五处可直接用 `rgen2`。这组改动花去前面省下的 987 步中的 74 步。最终定理仍依赖 `ax-13`。

**A4 只调用一次非退化构造。** [线段构造](proofs/segment.mm)中的 `pprchoose` 先选一个不同于给定经过点的辅助起点。起点与经过点不重合时沿用给定起点，重合时由端点律恢复介于关系。`pprapply` 使两种情形共用一个终点。展开到 `ppindep` 后，`ppbuild` 的使用从三次降为一次。保留原有接口的这项改写增加 1,444 步。另在六条证明中提取 12 处重复推导，节省 2,058 步，合计净省 614 步。

**数学审阅。** 大部分篇幅用于证明圆盘满足中性公理。其中，[A4](docs/proof.zh-CN.md#a4-的构造) 在有界圆盘内构造延长点，[A5](docs/proof.zh-CN.md#a5-反过来识别同一对系数) 从全等关系反推出同一对系数。下表每行统计该定理及其直接或间接引用的全部项目内证明，同一证明只计一次。两行有 3,177 步重叠。

| 审阅入口 | RPN 步数 | 核对要点 |
|---|---:|---|
| [`ppmodel`](proofs/total.mm#L6-L21) | 92,936 | 圆盘满足 `TarskiG` 要求的 A1–A7、A11 和直线条件。验证 A1–A5 时，通过比较归一化洛伦兹配对的平方是否相等，判定两条双曲线段是否全等。`dist` 在两点重合时取值为 1。 |
| [`ppantistruct`](proofs/klein.mm#L38-L47) | 11,735 | 仅凭点集和仿射区间即可断定该结构不属于 `TarskiGE`。关键在于[坐标估计](proofs/arith.mm#L114-L122)和[排除所有候选端点对](proofs/obstruction.mm#L89-L97)。 |

若已接受 `ppmodel` 的结论，只需精读 `ppantistruct` 及其依赖（共 11,735 步），就能掌握[否定 A10 的完整论证](docs/proof.zh-CN.md#五点与缺失的弦)。最后，核对 [`ppkleinmem`](proofs/total.mm#L125) 合并的两项结论，确认 [`ppkleing`](proofs/total.mm#L50) 与 [`ppkleinnot`](proofs/klein.mm#L67) 指向同一个结构。

| 文档 | English | 简体中文 |
|---|---|---|
| 维数公理与模型分离 | [Dimension two](variants/dimension-two/README.md) | [二维证明](variants/dimension-two/README.zh-CN.md) |
| 几何构造与定理索引 | [Proof guide](docs/proof.md) | [证明导读](docs/proof.zh-CN.md) |
| ProofScaffold 与核验 | [Collaboration and replay](docs/collaboration.md) | [协作与重放](docs/collaboration.zh-CN.md) |

## ProofScaffold 证明包

本节安装含 400 条证明的完整版。它与 [Cayley 仓的七条证明应用包](variants/README.md)同名，内容摘要不同。请分开设置 `SKFD_PATH`。需要 `ppf1fd` 的黎曼映射包以本节的完整版为依赖。

本包直接引用固定的 `setmm`，导出 400 条定理，包括 `ppindep` 和从单射推出映射的 [`ppf1fd`](proofs/compat.mm)。[黎曼映射定理包](https://github.com/epistemic-frontier/riemann-mapping-theorem)在四处复用后者。依赖保持单向。

使用 ProofScaffold 0.3.1，将[指定版本的数据库](sources.json)保存为 `../set.mm`。从仓库根目录运行，选用新的安装目录。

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

若根目录有 `skfd-lint.toml`，构建 wheel 时会一并打包。下游包运行 `lint --review` 时会收到相应提示。新增或修改规则文件会改变包的内容摘要，下游需同步更新锁定值。本分支用[演示规则](skfd-lint.toml)追踪黎曼映射包对 `ppf1fd` 的调用。**`ppf1fd` 仍受支持。**

[A9 重放](variants/dimension-two/link.py)沿用固定 ProofScaffold 0.1.0 的[原始包声明](variants/dimension-two/parallel-postulate.toml)，按存档摘要核对同一组证明文件。

[pyproject.toml](pyproject.toml) 声明[入口](package.mm)、直接依赖和所需的内容摘要。`uv build` 可生成供 `skfd install` 使用的 wheel。入口按 `proofs/order` 依次引入 61 个模块。与上游 48,618 条证明合卷后，共验证 49,018 条。 修改后可用 `python3 tools/package.py --write` 重新生成入口及包文件。原始证明和验收记录另行保留，仍可按下节独立重放。

## 重放原包

准备 Python 3.11 或更高版本、Git、Bash 和 C 编译器。在项目根目录执行下列命令，会下载 [sources.json](sources.json) 固定的上游版本。另附的离线验证包内已备好相应源码和根目录下的 `verify.sh`。

```sh
bash tools/replay.sh
```

脚本使用 `mmverify.py` 和 Metamath C 程序检查合并后的完整数据库，并将同一批证明接在全部上游个人研究区之前再验一次。ProofScaffold 逐条检查新增证明及六个故意截短的对照。脚本还核对原有公理的完整声明，并把结果与入库的报告逐项比较。

重放后，可从项目根目录运行以下命令查看完整声明。

```sh
cd build
./metamath 'set scroll continuous' 'read parallel.mm' 'verify proof *' \
  'show statement ppnegative /full' 'show statement ppindep /full' 'exit'
```

按 [proofs/order](proofs/order) 的次序把证明片段接到固定数据库之后，每相邻两份文件之间加一个换行符，即得 `build/parallel.mm`。普通逆波兰式文件就是证明源码，重放无需证明搜索、智能体调用或生成器。

## 重放二维公理

运行 `bash tools/replay.sh` 后，将 `CAYLEY` 设为[固定版本的 Cayley 仓库](https://github.com/epistemic-frontier/hyperbolic-cayley-model/tree/112ef47815fa313dfb0d7736d72896fa83c57c2d)的根目录。在本仓库根目录运行以下命令，用 Metamath C 核验 `pp2indep` 的直接证明。

```sh
python3 variants/dimension-two/check.py build/deps/set.mm/set.mm "$CAYLEY" build/metamath --quick
```

[直接证明](variants/dimension-two/evidence/direct.json)在原有 400 条证明上引入 11 条 Cayley 引理，新增 37 条证明。全库共验证 49,066 条，去掉全部上游个人研究区后验证 31,792 条。[正射线证明](variants/dimension-two/evidence/ray.json)使用完整的 Cayley 包，另行合卷验证 49,203 条。两个全库版本都通过 ProofScaffold 的 `mmverify` 和 Metamath C 核验，均未新增公理。两条路线的重放、源码再生成和压缩链接见 [ProofScaffold 命令](variants/dimension-two/README.zh-CN.md#从源码重放)。

## 压缩重放原包

在项目根目录运行 `bash tools/replay.sh --compressed`。脚本先完成原有审计，再单独检出[固定版本](sources.json)的 ProofScaffold 0.1.0。[压缩程序](tools/compress.py)只改动项目证明中 `$=` 与 `$.` 之间的内容。程序重新解码，对全部 400 条证明逐一比较逆波兰式标签和次序。原始证明与验收记录保持不变。

| 项目新增部分 | 原版 | 压缩版 |
|---|---:|---:|
| 字节数，含声明、注释和开头的换行符 | 744,087 | 337,849 |
| 存储操作数，含保存与取回 | 116,317 | 47,915 |

`mmverify` 与 Metamath C 程序均验证 `build/parallel.compressed.mm`。也可把 `build/parallel.extension.mm` 直接接在固定的 `set.mm` 后面，无需另加分隔符。把同一扩展接在所有上游个人研究区之前，得到 `build/main-only.compressed.mm`，两套验证器同样核过全部 31,744 条证明。摘要及总量见[核验记录](evidence/compression.json)，各条证明的成本见运行后生成的 `build/compression-by-label.json`。

## 数学来源

本构造源于苑明理的两篇预印本。以下版本的 Hexagon 页面分别记录了数学构思与写作贡献。

- [Hexagon 2612.01755v1](https://hexagonmath.org/2612.01755v1) · Five points and the parallel postulate: an algebraic proof of independence in Tarski geometry
- [Hexagon 2612.01745v1](https://hexagonmath.org/2612.01745v1) · The Cayley model of arithmetic expression geometry: cyclic readings and integral hyperbolic coordinates

第一篇给出 Tarski 几何构造，第二篇说明选取这五个点的 Cayley 模型背景。机检直接在实圆盘上验证所选坐标。这里记录的是本项目的形式化与复核结果，预印本的公开不代表上游已接收证明，也不代表同行评审已完成。
