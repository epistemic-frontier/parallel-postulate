# 五点与平行公设

[English](README.md) · **简体中文**

本项目给出了 [set.mm #787 所要求的模型分离](https://github.com/metamath/set.mm/issues/787#issuecomment-1374552392) 的 Metamath 证明。同一个具体结构属于 `TarskiG` 且不属于 `TarskiGE`。另一方面，现有欧氏模型取二维时同时属于这两个类。

| 定理 | 在 set.mm 中的结论 |
|---|---|
| [ppflatne](proofs/flat.mm) | `⊢ (TarskiG ∩ TarskiGE) ≠ ∅` |
| [ppnegative](proofs/total.mm) | `⊢ (TarskiG ∖ TarskiGE) ≠ ∅` |
| [ppindep](proofs/total.mm) | 上述两项的合取 |

三个结论都没有强制假设、变量或互异条件。[核验记录](evidence/report.json) 列出精确的 ASCII 语句、依赖的公理标签和证明计数。项目没有引入公理、定义、常量或变量，所有新增定理都附有完整的普通逆波兰式证明。所有项目 `.mm` 文件均使用英文注释。

## 模型证明了什么

取半径三的开圆盘，以仿射线段定义介于关系，以归一化 Lorentz 配对的平方相等定义全等关系。四个角点 `(±2,±2)` 和中心满足 A10 的前件。若结论中的两个端点存在，会推出 `4 ≤ 3`。同一结构还逐项满足 `TarskiG` 的定义，包括直线分量、任意线段复制、五段公理和完整的集合连续性。

这一模型分离结论在[固定版本的 set.mm](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm) 中成立。`df-trkg` 将维数公理 A8、A9 单列。[ppkleinld](proofs/dim.mm) 另证圆盘满足 A8。当前证明范围不含 A9、独立对象演算的可推导性谓词，也未覆盖论文中的全部有序域与参数。

[证明导读](docs/proof.zh-CN.md) 说明几何构造与关键定理的对应关系。[协作与重放](docs/collaboration.zh-CN.md) 记录六位证明智能体的分工、主智能体的整合工作和验收范围。

## 重放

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

## 数学来源

本构造源于苑明理的两篇稿件。项目初始化时，两篇稿件均在审，Hexagon 已预留编号。

- **hexagon:2612.01755v1** · Five points and the parallel postulate: an algebraic proof of independence in Tarski geometry
- **hexagon:2612.01745v1** · The Cayley model of arithmetic expression geometry: cyclic readings and integral hyperbolic coordinates

第一篇给出 Tarski 几何构造，第二篇说明选取这五个点的 Cayley 模型背景。机检直接在实圆盘上验证所选坐标。这里记录的是本项目的形式化与复核结果，不代表上游已接收证明或论文已发表。
