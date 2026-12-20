# Live collaboration and replay

**English** · [简体中文](collaboration.zh-CN.md) · [Project overview](../README.md)

Six agents worked concurrently as proof authors. The coordinator used the pinned Project 030 `Assignment` and `host()` transport on the research branch for one designated proof from each author. The complete modules contain further helpers. The authors worked in the same checkout, discussed interfaces and could read each other's files.

| Host identity | Receipt | Contribution |
|---|---|---|
| `/root/euclidean` | `ppflatne` | Euclidean witness, midpoint weights, continuity transport and projected segment weights |
| `/root/disk` | `ppdiskxy` | Radius bound, A3, normalized pairing, projection and copied length |
| `/root/ray` | `pprayex` | Ray elimination, convexity, coordinate embedding, segment images and A11 |
| `/root/separator` | `ppsepno` | Separation, A6, scalar extension coefficients and unit norm |
| `/root/tarski` | `ppnegax` | A10, Pasch, reverse segment transfer, A5 quantifiers and main-library compatibility |
| `/root/structure` | `ppmraw` | Structure projections, A4 and A5 assembly, lower dimension |
| `/root` | integration | Diagonals, missing chord, four-point formula, concrete model, final assertions and verification |

The directory `evidence/handoff` holds six requests, their authors' exact normal RPN replies, host identifiers and hashes. These identifiers record attribution within this run. They are not cryptographic identities. Requests use a project-specific schema and were issued for returning proofs during collaboration. They do not simulate a preexisting verified proof of the target.

The standard Project 030 edit pipeline takes a self-contained **normal RPN** seed with existing proved labels. This project extends a **compressed** upstream library with new labels. `tools/receive.py` uses the host file transport from the pinned research revision. `tools/reply.py` extracts a worker's named proof from a new module. The acceptance path uses mainline ProofScaffold and the compiled Metamath reference implementation. It does not claim `run_team` release acceptance, a metamath-knife run, or an L4 certificate.

## Reproduce

Run `bash tools/replay.sh` with Git, Bash, Python 3.11+ and a C compiler. The build downloads the three pinned repositories into `build/deps`. No model calls are needed for replay. The repositories must be reachable. To use already checked-out dependencies, execute the equivalent command below.

```sh
PYTHONPATH=/path/to/proof-scaffold/src python3 tools/check.py \
  --base /path/to/set.mm/set.mm --metamath /path/to/metamath
```

1. Verify the SHA-256 of the exact upstream bytes. Append the modules in `proofs/order`, rejecting any additional `$a`, `$c`, `$v`, `$f`, includes, incomplete proofs or unscoped assumptions.
2. Run the ProofScaffold copy of mmverify and the separate C reference implementation over the entire database. Check the positive full-verification message, proof count, axiom count and empty mandatory frames. Repeat the C check on the prefix ending before the first user mathbox with the identical proof suffix. Rebuild and compare all bytes.
3. Extract the new theorem environments in one pass using the pinned implementation behind `TheoremSlice.from_verified`. Submit all proofs to `ProofSession` from empty attempts. Reconcile the six replies with the actual labels, statements and RPN tokens. Reject a deliberately truncated version of each submitted proof.
4. Audit the original and combined axiom frames with the pinned `axiom_audit._frames` implementation. It reads the compressed upstream label calls. Check the concrete structure token by token in the neutral, negative, membership and lower-dimension statements. Check the hypotheses, variables, disjoint-variable pairs and exact statements of the three endpoints independently of the report lock.
5. Compare the deterministic report with `evidence/report.json`. It records contract digests, ordered essential hypotheses, dependencies inside this project, reachable axiom labels and exact step counts. The statements and proofs are readable in `proofs/`. Both databases, verifier logs and a fresh report appear in `build/`.

To review a changed statement or add a new proof, run the checks with `--record` locally and inspect the changes to the lock and the Metamath source together. Routine verification never updates the lock. Use a separate working directory for new live assignments.

## Reading the evidence

Of 400 added proof labels, 354 are reachable from `ppindep` including that label. The remainder include independent concrete checks, generic transfer lemmas, the lower-dimension proof and alternative formulations. Two of the six named handoffs, `ppdiskxy` and `pprayex`, are separately checked helpers. The main argument uses their individual coordinate bounds and implication forms. A receipt establishes which tokens were returned and verified. It does not imply that the returned label is a necessary step of the final theorem.

The original complete proof used seven labels from user mathboxes. [compat.mm](../proofs/compat.mm) records the original labels and credits. Five argument sequences are reproduced locally, one positivity fact is derived from ordered multiplication, and one bound-variable change uses stronger disjointness conditions available at both call sites. The second C check excludes **every** upstream mathbox.

The `ax-*` names in the report refer to the upstream logical and set-theoretic library. For example, `ax-10` is a predicate-calculus axiom. The geometric A10 discussed here is the property defined by `df-trkge`. The Euclidean structure can provide interval continuity to a convex image without supplying that image with the Euclidean axiom.

## Changing coordinates

The paper uses the open unit disk. Multiplication by 3 sends its marked coordinates to 0 and ±2. The affine interval predicate is unchanged under this common scaling. The chosen distance field is the squared Lorentz pairing, equal to one plus the paper's invariant at the original coordinates. Only equality of distances enters the Tarski predicates. The five displayed Euclidean coordinate functions in `points.mm` retain the paper's unscaled fractions. We do not infer an isomorphism of marked diagrams just from their membership proofs.
