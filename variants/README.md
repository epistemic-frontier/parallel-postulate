# Two compact proofs of model separation

The original normal RPN sources and their replay remain separate. Choose **one** suffix. Never load both or append either to the original extension.

| Suffix | Load first | Additional proofs | Decoded operations reachable from `ppindep` beyond set.mm |
|---|---|---:|---:|
| [Cayley-Parallel-Light.mm](Cayley-Parallel-Light.mm) | set.mm and the Cayley package | 7 | 42,716 including 42,155 in the package |
| [Parallel-Postulate-42370.mm](Parallel-Postulate-42370.mm) | set.mm | 351 | 42,370 |

The consumer imports only `ppflatg`, `ppkleing` and `ppkleinnot` directly from the package. It spends 561 additional operations. The standalone proof includes its selected shared lemmas and changes how premises are used in A4 and in model assembly. It preserves all 320 original theorem interfaces needed by `ppindep`. Both suffixes prove the same three closed endpoints. The counts include saving and recalling subproofs. They measure storage operations, not verifier time.

Use the [pinned Cayley checkout](https://github.com/epistemic-frontier/hyperbolic-cayley-model/tree/1deb9b5b2ef8ecbfe5283bc8f139fad33b54f873) next to this checkout. The commands below run from the parallel-postulate root. Skip the first command if you already have the pinned set.mm and Metamath executable. The check verifies hashes, proof and axiom counts, all proofs and the closed endpoints, separately for each version. The other fields in [lock.json](lock.json) record measurements with [ProofScaffold](https://github.com/epistemic-frontier/proof-scaffold/tree/e1a59c2d5e677a918efcdc25993114df4a018fbd).

```bash
bash tools/replay.sh
python3 ../hyperbolic-cayley-model/tools/materialize.py --out build/cayley
python3 variants/check.py build/deps/set.mm/set.mm build/cayley/cayley.mm build/metamath
```

## 两种紧凑证明

共享包版在 Cayley 包之后增加七条证明，直接使用三个模型结论。独立版单独接在固定的 set.mm 后面，已经含有所用的共享引理。两者都证明相同的三个闭合终点。二选一，切勿与原仓证明或另一版本拼接。上面的命令分别核验两份完整数据库。原仓普通 RPN 源码的核验入口保持不变。

Mathematical construction by Mingli Yuan. Source proof credits follow the original project and the [Cayley package](https://github.com/epistemic-frontier/hyperbolic-cayley-model/blob/1deb9b5b2ef8ecbfe5283bc8f139fad33b54f873/CITATION.cff). Selection, refactoring and replay assisted by OpenAI Codex.
