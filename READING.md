# Reading the paper

Start with the two-bin example in [Section 1](paper/sections/introduction.tex) and the [model in Section 2](paper/sections/model.tex). The example approaches 3/2 while the optimum stays fixed. This explains why a bound at infinity is not an absolute bound.

## Three routes through the results

- Asymptotics, upper bound (Theorem 1.1). Sections 3–4 and Appendices A–B. Follow the larger items that mark the blocks. The suffix inherits a packing, so the warm-start bound charges only new bins. The bound on the expectation is uniform even if the number of tiny items grows without bound at fixed optimum.
- Asymptotics, strict lower bound (Theorem 1.2). Sections 5–6 and Appendices C–D. Section 5 transfers a rate from an independent stream to a batch of fixed composition. Section 6 uses a single payment at a bounded stopping time to prove a gain over a complete return cycle. The [witness guide](ARTIFACT-GUIDE.md) distinguishes coarse bounds, the settlement dictionary and the 22 exact nodes.
- Finite and absolute bounds. Start with the price cut in Section 7. Section 8 splits according to the price deficit. A large deficit gives the result by clipped drift. Otherwise, fix the smallest ⌈k/6⌉ marked items before shuffling and use the largest of their sizes to set the fees for the cut. Table 3 and Appendix G bound the expected maximum prefix sum for two comparison vectors, L and H. For Theorem 9.1 go directly to Section 9 and Appendices E–F. The absolute bound needs neither finite threshold.

The two-bin example and Theorem 8.1 reduce the absolute supremum to the maximum of the first 77 layer suprema. Each layer still allows arbitrarily many items. Section 10 discusses what remains open; the manuscript does not assert convergence of the layers or an exact absolute ratio.

## Build the research summary

From the repository root, run `pdflatex -no-shell-escape -halt-on-error RESEARCH-SUMMARY.tex` in a writable copy with the same TeX installation. The three-page summary covers only the four results in the paper.

## Build the paper

From `paper/` use a current TeX installation with pdfLaTeX, BibTeX, Latin Modern, AMS packages, mathtools, geometry, booktabs, TikZ, microtype, xcolor and url. No shell escape or external figures are needed. The source includes the bibliography database and the formatted bibliography. In a writable copy, run:

```text
pdflatex -halt-on-error -interaction=nonstopmode main.tex
bibtex main
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

The output is `main.pdf`. Check `main.log` and `main.blg` for unresolved references or citations. Full TeX installations provide navigation via hyperref. The source also supports a limited installation without its key-value dependency. Only in that fallback case, after the final pass, run `python -B pdf_navigation.py` with PyMuPDF installed if bookmarks and links are desired. The script changes metadata and navigation, not mathematical content. Line breaks, timestamps and PDF bytes can differ across installations.
