# Use the parallel postulate through a proof dependency

[中文说明](#在下游引用平行公设) · [Consumer manifest](consumer/pyproject.toml) · [One-step test](consumer/check.mm) · [Locks](lock.json)

The seven proofs live in the [Cayley application](https://github.com/epistemic-frontier/hyperbolic-cayley-model/tree/2ac9d3e23f822a3be5b8aaf85fa1aea7f82f2a6f/applications/parallel-postulate). They form an optional ProofScaffold unit named `parallel-postulate`. The geometry core has no dependency on this application. This repository's [consumer](consumer/) imports only that unit. Its one-step `ppcheck` checks exactly the statement exported by `ppindep`. The seven proofs and the 554 geometry proofs do not occur in the consumer's payload.

| Target | Proofs above the foundation | Operations reachable from `ppindep` beyond set.mm |
|---|---:|---:|
| Shared geometry and its application | 554 + 7 | 42,155 + 561 = 42,716 |
| [Independent compact proof](Parallel-Postulate-42370.mm) | 351 | 42,370 |

These are separate builds. The standalone proof and the original normal RPN development each contain labels shared with the packaged proof. Do not load them together. The one-step interface test is excluded from the table. Storage figures measure decoded proof steps in the original representations.

For the stronger endpoint `pp2indep` use the [separate two-dimensional application](dimension-two/README.md). Its proof counts are outside this table. [二维应用](dimension-two/README.zh-CN.md)另行验证两个模型的 A8 与 A9。

## Check both routes

Use Python 3.11 or later, [ProofScaffold 0.1.0](https://github.com/epistemic-frontier/proof-scaffold/tree/e1a59c2d5e677a918efcdc25993114df4a018fbd), and the pinned set.mm and Metamath executable from the [project replay](../tools/replay.sh). From this repository root, point `CAYLEY` at a checkout containing the optional application. The two source trees need no particular relative layout.

```sh
python3 variants/check.py build/deps/set.mm/set.mm build/metamath --cayley "$CAYLEY"
```

For a wheel check, replace `--cayley "$CAYLEY"` with `--wheels "$CORE_WHEEL" "$APPLICATION_WHEEL"`. The installer reads each unit's own metadata. Install into a fresh proof path when switching between the original full-source distribution and the seven-proof unit with the same name. The build checks all payload digests, direct dependency pins, link order, closed endpoints and proof counts. The linked proof is checked with mmverify and C Metamath. The standalone route is checked independently with C Metamath.

## 在下游引用平行公设

七条证明只在 Cayley 仓的 `applications/parallel-postulate` 子包中维护。原仓的完整普通证明和单文件紧凑证明仍能分别复核。下游选用共享包时，先安装固定版 `setmm`、几何核心、平行公设应用包。安装器每次安装一个单元，依赖声明负责解析路径中的包并核对摘要。请直接指向应用子目录或独立 wheel。

应用包的七条证明沿用[原始标签和证明内容](https://github.com/epistemic-frontier/parallel-postulate/blob/8229c2de111e3b09a40c35c33718595b617fd7e4/variants/Cayley-Parallel-Light.mm)。`ppflatne`、`ppnegative`、`ppindep` 是三个闭合终点。下游只需引用 `parallel-postulate` 即可使用它们。若还需直接使用几何核心的定理，另列相应直接依赖。接口测试 `ppcheck` 是独立的一步。原数学构造由苑明理提出，形式证明、拆包与核验由 OpenAI Codex 协助完成。
