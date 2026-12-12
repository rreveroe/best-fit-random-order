# Best Fit bin packing in random order

| [Research Summary ↗](RESEARCH-SUMMARY.pdf) | [Full Paper ↗](paper/main.pdf) |
|---|---|
| Start here for the main results and proof ideas. | Read the complete proofs and technical appendices. |

[Reading guide](READING.md) · [Lean proofs](THEOREM-TO-LEAN.md) · [Reproduce Table 3](computation/README.md) · [Citation](CITATION.md)

How much does a uniform shuffle help Best Fit? With only two optimal bins, the expected ratio can approach 3/2. With at least 78 optimal bins, it is at most 1.49995. As the optimum grows, even that bound leaves substantial room for improvement.

## Results in the manuscript

Fix a nonempty finite list of real sizes in (0, 1]. Shuffle the labels uniformly, even when sizes coincide. Starting from empty, Best Fit puts each item into the fullest feasible unit bin, breaking ties by opening order. Exact fits count. It opens a new bin only if none fits.

Let k be the offline optimum and B the number of bins used. Write Up(k) for the supremum of E[B]/k over instances of optimum k. There is no bound on the number of items at fixed k.

| Question | Bound | Paper |
|---|---|---|
| How bad can a shuffle be in expectation, at any scale? | R = sup Up(k) ≤ 34/21, with no additive term. | Theorem 9.1 |
| When is the ratio uniformly below 3/2? | Up(k) ≤ 29999/20000 = 1.49995 for every k ≥ 78. This threshold is sufficient, not claimed to be minimal. | Theorem 8.1 |
| How large can the limiting upper envelope be? | limsup Up(k) ≤ 4/3. Every instance satisfies `E[B] ≤ 4k/3 + 8000 k^(9/10)`. | Theorem 1.1 |
| Can the asymptotic loss exceed one sixth? | Yes. Replicating one fixed multiset gives a limiting expected ratio strictly above 7/6. | Theorem 1.2 |

The [paper](paper/main.pdf) is an unrefereed research manuscript. The four bounds above have local incremental Lean audits. See [verification and AI assistance](VERIFICATION.md) for the scope of those checks and the proof objects reused.

## Work in progress — not part of the four results above

Internal follow-up arguments suggest the following stronger bounds. Their proofs and calculations are not included in this repository, and the Lean audits above do not cover them. These provisional claims may change; please do not cite them as results of the paper.

- Absolute ratio: R ≤ 8/5.
- Strict improvement over 3/2: Up(k) ≤ 1.49995 for every k ≥ 38.
- Non-strict bound: Up(k) ≤ 3/2 for k ≤ 6 and for k ≥ 18. If confirmed, only k = 7 through 17 could give a ratio above 3/2.

Whether R equals 3/2 and whether Up(k) converges remain open here. Updates will distinguish new arguments from results with published proofs and machine checks.

## Reproduce or inspect the results

- Start with the [summary](RESEARCH-SUMMARY.pdf) or follow one of three [reading routes](READING.md). The full title is “Absolute, Finite-Size, and Asymptotic Bounds for Best Fit Bin Packing in Random Order”.
- From `computation/`, run `python -B verify.py` with Python 3.10 or newer. This recomputes the expected peaks of two comparison lists, not simulated Best Fit runs. See the [finite witness guide](ARTIFACT-GUIDE.md) for Appendices D, F and G.
- For the formal statements, start at [BFShared](lean/BFShared.lean), then use the [theorem map](THEOREM-TO-LEAN.md) and [explicit build targets](LEAN.md). The earlier 149-bin theorem is separate.
- For a reproducible snapshot, record the commit and check [SHA256SUMS](SHA256SUMS) before building. See the [version notes](RELEASE-NOTES.md).

## Licensing

The proof and computation code is licensed under Apache-2.0. The paper and its LaTeX sources are not covered by the software license. See [licensing and scope](RIGHTS.md) and [third-party notices](THIRD_PARTY_NOTICES.md).
