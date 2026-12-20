# AI attribution and contribution evidence

[Citation](../CITATION.cff) · [Provenance](../AUTHORSHIP_AND_PROVENANCE.md) · [Machine-readable ledger](provenance.json)

逐项区分研究构思、证明、工具、审查和机检。宿主标识只用于回查任务。作者身份、模型版本和独立审稿须另有证据。

Each question below is an editorial summary of the documented objective. The sources do not establish first utterance dates. “Codex” is a disclosed tool or Git credit. No underlying model version is inferred. Each result is limited to its cited artifact.

## Initial handoffs

The [receipts](../evidence/handoff/receipts.json) first appear here at [ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee). Open a label for the archived reply and its goal for the request. The final column concerns the ordinary `ppindep` closure. A checked helper can lie outside it.

| Target | Host label | Assigned goal | Module | RPN steps | In closure |
|---|---|---|---|---:|:---:|
| [`ppflatne`](../evidence/handoff/ppflatne/response.json) | `/root/euclidean` | [Euclidean intersection is inhabited](../evidence/handoff/ppflatne/request.json) | [flat](../proofs/flat.mm) | 8 | Yes |
| [`ppnegax`](../evidence/handoff/ppnegax/response.json) | `/root/tarski` | [Five inputs and nonexistence of the two witnesses refute A10](../evidence/handoff/ppnegax/request.json) | [nonflat](../proofs/nonflat.mm) | 35 | Yes |
| [`ppdiskxy`](../evidence/handoff/ppdiskxy/response.json) | `/root/disk` | [Both coordinates in the radius-three disk are below three](../evidence/handoff/ppdiskxy/request.json) | [disk](../proofs/disk.mm) | 195 | No |
| [`ppsepno`](../evidence/handoff/ppsepno/response.json) | `/root/separator` | [The bounded ray coordinates exclude convex interpolation](../evidence/handoff/ppsepno/request.json) | [arith](../proofs/arith.mm) | 657 | Yes |
| [`pprayex`](../evidence/handoff/pprayex/response.json) | `/root/ray` | [Eliminate the weights in the horizontal ray](../evidence/handoff/pprayex/request.json) | [ray](../proofs/ray.mm) | 73 | No |
| [`ppmraw`](../evidence/handoff/ppmraw/response.json) | `/root/structure` | [Assemble the neutral structure from component obligations](../evidence/handoff/ppmraw/request.json) | [structure](../proofs/structure.mm) | 263 | Yes |

Request and response digests cover the raw files. The target, foundation hash, host field, conclusion and ordered normal proof were checked separately. The original receipt belongs to the original reply. A derived artifact can point back to it with an explicit transformation record.

### What changed below an unchanged reply

The six local proofs still match their replies. The table compares each target’s transitive project dependencies at the receipt commit and in the present ordinary source. Counts include the target and exclude set.mm. The changed-body column lists existing dependencies with revised RPN.

| Target | First | Current | Added dependencies | Changed bodies |
|---|---:|---:|---|---|
| `ppflatne` | 5 | 5 | — | — |
| `ppnegax` | 2 | 2 | — | — |
| `ppdiskxy` | 7 | 7 | — | — |
| `ppsepno` | 4 | 6 | `ppaddswap`, `ppwall` | `ppsep`, `ppsepsum` |
| `pprayex` | 5 | 5 | — | — |
| `ppmraw` | 11 | 12 | `ppinmem` | `ppmassemble` |

No earlier dependency was dropped in these six comparisons. No common contract digest changed. Reuse the original credit for the local reply and cite the refactor separately for changed dependencies.

## Contribution records

### PP01 · How can Cayley geometry address set.mm issue 787?

Five marked points distinguish the Euclidean witness from failure of A10 in the Klein model.

The paper credits Mingli Yuan with proposing the approach and OpenAI Codex with assistance on the construction, common extension formula and checks. The independence result is classical. The formal endpoint separates models over the pinned library.

[c447a7e4](https://github.com/epistemic-frontier/parallel-postulate/commit/c447a7e463443cea8f0d289a657e58cb6b4beffb) · [ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee) · [PR #1](https://github.com/epistemic-frontier/parallel-postulate/pull/1) · [External source](https://hexagonmath.org/2612.01755v1) · [proof.md](../docs/proof.md) · [flat.mm](../proofs/flat.mm) · [points.mm](../proofs/points.mm)

### PP02 · How were the two models assembled?

Six receipts cover six initial normal RPN proofs. The guide assigns assembly to the coordinator.

The flat module credits the Codex proof team. The collaboration guide records broader work by host role. Only the named replies can be reconciled individually. The checkout was shared.

[ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee) · [14e901d3](https://github.com/epistemic-frontier/parallel-postulate/commit/14e901d3f547ba668d144fca5bd35c2d9a7587b9) · [PR #1](https://github.com/epistemic-frontier/parallel-postulate/pull/1) · [flat.mm](../proofs/flat.mm) · [collaboration.md](../docs/collaboration.md) · [receipts.json](../evidence/handoff/receipts.json) · [total.mm](../proofs/total.mm)

### PP03 · Which earlier work is preserved by the compatibility lemmas?

The compatibility module reconstructs seven mathbox results over the main library. The linked Riemann project uses ppf1fd.

The original f1fd is credited to BTernaryTau, 5 December 2026. The module retains all seven upstream credits. Local reconstruction, original statement and later reuse are separate contributions.

[ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee) · [PR #1](https://github.com/epistemic-frontier/parallel-postulate/pull/1) · [External source](https://github.com/metamath/set.mm/blob/4117c0ced28d4395f52d6f28021dbd4e7ee37e20/set.mm#L582582-L582585) · [compat.mm](../proofs/compat.mm)

### PP04 · What do the witnesses establish?

The README revision separates semantic model separation, continuity and dimension claims. The Cayley core later supplies separate upper dimension results.

PR 2 records changes to both guides. Its merge does not establish who reviewed the mathematics. No syntactic independence or external acceptance is asserted.

[413db348](https://github.com/epistemic-frontier/parallel-postulate/commit/413db348964a230053f1935601c4b902885df7d5) · [ce0b6a6e](https://github.com/epistemic-frontier/parallel-postulate/commit/ce0b6a6e669f4dae51105e7c76a1cd24204f99f1) · [PR #2](https://github.com/epistemic-frontier/parallel-postulate/pull/2) · [proof.md](../docs/proof.md)

### PP05 · How did sharing change witness constructions?

Two stages retained the 363 original contracts. The last stage kept all 381 preceding contracts and added 19 helpers including pprchoose and ppwdual.

The integration commit credits Codex. No individual author is identified for each new helper. Frame equality alone cannot establish exact inlining. The RPN totals include helper bodies.

[0b88d88d](https://github.com/epistemic-frontier/parallel-postulate/commit/0b88d88d8709dfa9951a365f0dfa79605c3336dd) · [050d9058](https://github.com/epistemic-frontier/parallel-postulate/commit/050d9058d599f8ca7c0c7a7cb3b8e81dba15efe1) · [PR #3](https://github.com/epistemic-frontier/parallel-postulate/pull/3) · [segment.mm](../proofs/segment.mm) · [ppsepx.mm](../proofs/ppsepx.mm) · [obstruction.mm](../proofs/obstruction.mm) · [report.json](../evidence/report.json)

### PP06 · Which unit was installed?

The full package supplies 400 proofs. The consumer selects a seven-proof Cayley application by digest.

The source header credits Codex for assembly. Commit 050d905 carries a Codex trailer. Only the full 0.1.0 package supplies ppf1fd. The Cayley application has version 0.1.1.dev0. The 351-proof compact file has a third assembly path.

[a5d2a8e1](https://github.com/epistemic-frontier/parallel-postulate/commit/a5d2a8e1847af4e0c25cfd60d6c2801b5db114b5) · [8229c2de](https://github.com/epistemic-frontier/parallel-postulate/commit/8229c2de111e3b09a40c35c33718595b617fd7e4) · [050d9058](https://github.com/epistemic-frontier/parallel-postulate/commit/050d9058d599f8ca7c0c7a7cb3b8e81dba15efe1) · [74a90551](https://github.com/epistemic-frontier/parallel-postulate/commit/74a90551751b2e6643961a302740aee695c3cfcc) · [PR #3](https://github.com/epistemic-frontier/parallel-postulate/pull/3) · [External source](https://github.com/epistemic-frontier/hyperbolic-cayley-model/blob/2ac9d3e23f822a3be5b8aaf85fa1aea7f82f2a6f/applications/parallel-postulate/package.mm) · [package.py](../tools/package.py) · [README.md](../variants/README.md) · [lock.json](../variants/lock.json) · [pyproject.toml](../variants/consumer/pyproject.toml)

### PP07 · Do the databases reproduce?

ProofSession rejects six truncations. Metamath C and mmverify check the full and pre-mathbox builds. All 400 compressed proofs restore the source label streams.

These are results of two implementations and replay. They confer no personal authorship. The compact variant and dependency consumer have separate counts and checks.

[ff29af08](https://github.com/epistemic-frontier/parallel-postulate/commit/ff29af0806160ede1594a0fa0320bbe4ad6032ee) · [050d9058](https://github.com/epistemic-frontier/parallel-postulate/commit/050d9058d599f8ca7c0c7a7cb3b8e81dba15efe1) · [PR #3](https://github.com/epistemic-frontier/parallel-postulate/pull/3) · [check.py](../tools/check.py) · [compress.py](../tools/compress.py) · [report.json](../evidence/report.json) · [compression.json](../evidence/compression.json) · [check.py](../variants/check.py)

## Two-dimensional application · 21 December 2026

Mingli Yuan requested completion of the dimension axioms using Cayley geometry and ProofScaffold. OpenAI Codex assisted with the two bisector arguments, the conversion to `istrkg3ld`, the Metamath derivations, the replay scripts, the control tests and the bilingual notes. The [application](../variants/dimension-two/README.md) reuses the existing five-point obstruction and the Cayley affine lemmas. The [locked inputs](../variants/dimension-two/lock.json) and [machine checks](../variants/dimension-two/evidence/) document this extension separately from the original handoffs. No new human review is recorded.

## This record

OpenAI Codex prepared this candidate metadata, compared the source artifacts and ran local checks on 20 December 2026. The request came from Mingli Yuan. This later work is separate from the historical contributions. No approval of this draft by the named contributor is assumed.
