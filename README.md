# Absolute, Finite-Size, and Asymptotic Bounds for Best Fit Bin Packing in Random Order

[Paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [Reading guide](READING.md) · [Lean sources](lean/) · [Reproduce Table 3](computation/README.md) · [Citation](CITATION.md)

Sihan Shen  
School of Mathematical Sciences, Shanghai Jiao Tong University, Shanghai, China

Unrefereed research manuscript. All four main results have local incremental Lean audits. See the [verification record](VERIFICATION.md) for what was checked and which compiled dependencies were reused.

## How much does shuffling help Best Fit?

Fix a nonempty finite instance of real sizes in (0, 1] and shuffle the labels uniformly, even when sizes coincide. Best Fit starts empty and uses the fullest feasible unit bin, breaking ties by opening order. Exact fits count. It opens a bin only if none fits.

Write k for the offline optimum and B for the number of bins used. Let `Up k` be the supremum of the expected count divided by k over instances with that optimum. There is no bound on the number of items at fixed k.

| Scale | Result | Paper |
|---|---|---|
| Absolute | The supremum over all positive layers is at most 34/21, without an additive term. | Theorem 9.1 |
| Finite | For every integer k ≥ 78, `Up k` ≤ 29999/20000 = 1.49995. This is a sufficient threshold. | Theorem 8.1 |
| Asymptotic upper | The limsup of `Up k` is at most 4/3. For every instance, \(\mathbb{E}B\le 4k/3+8000k^{9/10}\). | Theorem 1.1 |
| Asymptotic lower | The limsup is strictly greater than 7/6. Replicating one fixed multiset gives a limiting expected ratio above 7/6. | Theorem 1.2 |

## Where to start

- For the arguments, read [Sections 1–2 and the route for your result](READING.md). Reading the paper requires no software beyond a PDF reader.
- For Table 3, run `python -B verify.py` from `computation/` with Python 3.10 or newer (standard library only). This recomputes the mean peaks of comparison vectors L and H, not Best Fit runs. See the [finite witness guide](ARTIFACT-GUIDE.md) for Appendices D, F and G.
- For the formal statements, start at [BFShared](lean/BFShared.lean), then use the [theorem map](THEOREM-TO-LEAN.md) and [explicit build targets](LEAN.md). The older theorem for k ≥ 149 is retained separately.

[Verification scope and AI contributions](VERIFICATION.md) · [Version notes](RELEASE-NOTES.md)

## Licensing

The original proof and computation code is available under Apache-2.0. The paper and its LaTeX sources are not covered by the software license. See [Licensing and scope](RIGHTS.md).
