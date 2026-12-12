# Verification scope and AI assistance

## What was checked

The manuscript gives mathematical proofs of Theorems 1.1, 1.2, 8.1 and 9.1. Local incremental Lean audits cover the four main bounds. The following distinctions matter when interpreting the evidence.

| Evidence | What it establishes | Limit |
|---|---|---|
| [Recorded Lean output](evidence/entry-checks.txt) | The recorded types and axiom sets for the uniform upper estimate, both limsup bounds, the 78-bin bound, the absolute bound, the earlier 149-bin bound and its table witness. | Selected lines from locked incremental runs, not a fresh verification of this checkout. |
| [Appendix D witnesses](ARTIFACT-GUIDE.md) | Coarse inequalities, a terminal lookup bound, and the signed statistic at each of 22 interpolation nodes enter the strict lower proof. | The node equality does not certify each of the three reported components separately. The finite statistic needs a further transfer to a complete cycle and to fixed composition. |
| Appendix F | Lean counts finite comparison events and evaluates comparison means and barriers. | The counts concern comparison populations; application to actual instances requires additional arguments. |
| [Appendix G](ARTIFACT-GUIDE.md) | Lean proves the two peak bounds from 89 arithmetic leaves. [Python](computation/README.md) recomputes the integer sums for L and H. | The optional comparison with Lean leaf data reads source text. Neither Python command runs the Lean kernel. |

The three root audits used Lean 4.24.0 and pinned dependencies. The absolute audit reused proof objects including certified rows. The asymptotic audit reused compiled dependencies including generated node proofs. The [78-bin audit](evidence/Deterministic.lean) reused compiled objects and checked the exact theorem type after importing `BFAbsolute.Rank78` alone. The selected output omits build diagnostics. The four main conclusions depend only on `propext`, `Classical.choice` and `Quot.sound`.

The absolute bound assumes no external packing cap. The 78-bin theorem has no table hypotheses and does not use the earlier 149-bin theorem. That supplementary result gives 1.49999 from 149 via a separate certificate, not 1.49995 from 78.

The [source map](THEOREM-TO-LEAN.md) also points to intermediate results; the excerpt is not a separate audit of every such declaration. Lean checks formal statements, not the correspondence of every sentence, the typesetting, or external programs. An independent cold rebuild would need its own [environment and build record](LEAN.md).

## AI assistance

The sole author developed the mathematical proofs in collaboration with AI tools and is responsible for the contents. AI tools wrote the English manuscript and Lean code, prepared the research summary and assisted with computational checks, documentation and internal review. See “Verification and AI assistance” on page 57 of the [paper](paper/main.pdf) for the detailed division of work. Neither the machine checks nor the internal readings constitute external peer review.
