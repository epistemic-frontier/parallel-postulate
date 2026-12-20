# Authorship and provenance

[Citation](CITATION.cff) · [Item-level contributions](docs/AI_ATTRIBUTION.md) · [Evidence ledger](docs/provenance.json)

完整包、七条证明的应用包和单文件紧凑证明应分开引用。六份交接回执中四条进入 `ppindep` 的依赖闭包。

## Citable snapshot

**Five points and the parallel postulate in Metamath** · 0.1.0 · [source tree](https://github.com/epistemic-frontier/parallel-postulate/tree/74a90551751b2e6643961a302740aee695c3cfcc) · 20 December 2026

`74a90551751b2e6643961a302740aee695c3cfcc`

Cite the full Metamath project and the mathematical paper separately. For the seven-proof application, record its Cayley repository, path, commit and payload. The one-step consumer is an interface check.

The related [Hexagon 2612.01755v1](https://hexagonmath.org/2612.01755v1) record credits Mingli Yuan, discloses OpenAI Codex and reports human understanding of **some parts**. Its CC BY 4.0 terms and understanding declaration apply to that paper. No software license was inferred for this repository.

The CFF commit identifies the source being cited, before the addition of this record. Version numbers come from `pyproject.toml`. Only a recorded release warrants a release date. Mingli Yuan is the proposed bibliographic credit. The contribution ledger preserves additional credits at their documented scope.

## Evidence and limits

Three builds share labels. The 400-proof original is the supplier of `ppf1fd` to the Riemann project. The seven-proof Cayley application was copied from the historical `variants/Cayley-Parallel-Light.mm`. Its current consumer imports `ppindep`. The 351-proof standalone suffix is a third build. Its lock hashes the foundation **plus** the suffix. Compare their [separate records](variants/lock.json).

For inherited mathematical work, keep the upstream credits in [compat.mm](proofs/compat.mm). These include BTernaryTau (`f1fd`), Alexander van der Vekens (`fv1prop`, `fv2prop`), Glauco Siliprandi (`max1d`, `max2d`), Steven Nguyen (`mulgt0b2d`) and Gino Giotto (`cbvmpovw2`). Retain the distinction between a local proof, a restricted formulation and the original statement.

## Ordinary proof history

| Snapshot | Project proofs | RPN steps | Endpoint closure | Closure steps |
|---|---:|---:|---:|---:|
| [ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee) | 363 | 136,958 | 320 | 125,970 |
| [0b88d88d](https://github.com/epistemic-frontier/parallel-postulate/commit/0b88d88d8709dfa9951a365f0dfa79605c3336dd) | 381 | 117,844 | 338 | 107,774 |
| [050d9058](https://github.com/epistemic-frontier/parallel-postulate/commit/050d9058d599f8ca7c0c7a7cb3b8e81dba15efe1) | 400 | 116,317 | 354 | 105,286 |

The closure includes `ppindep` itself. The baseline [ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee) retains 363 interfaces. Across that comparison, 102 earlier proof bodies changed and 37 labels were added. Re-encoding the current ordinary proofs gives 47,915 stored operations with 400 exact RPN round trips. See [the compression lock](evidence/compression.json).

## Reproduction inputs

Use [sources.json](sources.json) for the set.mm revision, the C verifier and ProofScaffold. The [project guide](README.md) describes the actual commands. The project and installation payload hashes have different inputs.

Host transport [c107bef3](https://github.com/epistemic-frontier/proof-scaffold/commit/c107bef31f371da78866008bbfc2db3f52bf8ce7) · proof checks [3a3f6ea3](https://github.com/epistemic-frontier/proof-scaffold/commit/3a3f6ea3140a18e843bebc8a07a226de4e70fa49) · compression and packaging [e1a59c2d](https://github.com/epistemic-frontier/proof-scaffold/commit/e1a59c2d5e677a918efcdc25993114df4a018fbd).

## Maintaining the record

1. Keep the original task, raw replies, source commit, statement, mandatory hypotheses and distinct-variable restrictions. Preserve prior credits alongside any new role.
2. For each edit, retain the parent and child hashes, labels, dependency changes and transformation. Check byte equality for a copy, ordered expansion for compression, and inlining for a claimed reversible helper. A matching interface alone supports only a statement comparison.
3. For a package move, record the origin path and commit as well as the receiving unit, version, entry and payload digest. Test consumers separately and keep their installation paths distinct.
4. Record failures as well as successes. Distinguish automated verification, source review and human assessment. Git names, trailers, worker IDs and hashes alone cannot authenticate an author or establish independent review.
5. At release, update the CFF and append a new ledger snapshot after reviewing the previous one. Do not replace historic packets or silently move an earlier claim to the latest commit.

The companion JSON uses SHA-256 on raw files unless a field names tokens. Token digests join whitespace-delimited tokens with a single ASCII space and no trailing newline. Null means unestablished. No part of this ledger is a digital signature.
