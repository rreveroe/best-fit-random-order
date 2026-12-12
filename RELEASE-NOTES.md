# Manuscript and artifact notes

The [manuscript](paper/main.pdf) is unrefereed. The [three-page summary](RESEARCH-SUMMARY.pdf) introduces its four results. The repository may change; cite a specific revision. The provisional follow-up bounds in the README are outside the scope of the manuscript and the audits described here.

## Results

The paper bounds the absolute random-order ratio by 34/21. For every offline optimum of at least 78, the layer supremum is at most 29999/20000 (1.49995). The limsup is strictly greater than 7/6 and at most 4/3. The paper also gives a uniform finite-instance upper estimate and a fixed family witnessing the strict lower bound.

## Contents and scope

- English PDF, LaTeX sources and bibliography, with a [reading guide](READING.md).
- Section 8 and Appendix G use a fixed batch of marked items. Table 3 gives two comparison vectors, L and H. [Recompute their peak bounds](computation/README.md) from `computation/` with `python -B verify.py` (Python 3.10+, standard library). Adding `--lean ../lean` compares leaf data without running Lean.
- [Lean source map](THEOREM-TO-LEAN.md), pinned package revisions, generated witnesses and [build instructions](LEAN.md). The earlier theorem for optima of at least 149 is supplementary and uses a different certificate.
- [Verification and AI disclosure](VERIFICATION.md). Local incremental audits cover all four main bounds and the supplementary threshold. The [78-bin audit](evidence/Deterministic.lean) is separate from the other two root audits. See [selected output](evidence/entry-checks.txt). No independent cold rebuild or external review is claimed.

See [citation instructions](CITATION.md) for how to identify the exact paper, sources and computations together.
