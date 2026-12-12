# Citing the manuscript and software

For the mathematical results, use the author and title printed on the [paper](paper/main.pdf). The manuscript is unrefereed. The [research summary](RESEARCH-SUMMARY.pdf) is a reading aid, not a separate paper. The work-in-progress section of the README is not part of the manuscript.

For the accompanying software, cite the repository and the complete revision you inspected. In a checkout, run `git rev-parse HEAD` to obtain the revision. On GitHub, press y on a file page to get a permanent link to that version. Use the same revision for the paper, theorem map, Lean source tree, dependency locks and computation scripts.

- Repository: https://github.com/rreveroe/best-fit-random-order
- Manuscript: [Absolute, Finite-Size, and Asymptotic Bounds for Best Fit Bin Packing in Random Order](paper/main.pdf)
- Software citation metadata: [CITATION.cff](CITATION.cff)

Before building, check the distribution from its root using `sha256sum -c SHA256SUMS` with GNU coreutils. The manifest covers the tracked files other than itself. This checks listed bytes, not the absence of extra files or the validity of proofs. Report the Lean version, the declaration checked and any use of precompiled objects.
