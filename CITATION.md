# Citing a version

Cite the specific version you used. Prefer a version-specific persistent identifier if one has been assigned. Otherwise give the repository URL and full commit, with `paper/main.pdf` for the manuscript. A branch name or a list of mathematical results does not uniquely identify a version.

Suggested format:

> Sihan Shen. Absolute, Finite-Size, and Asymptotic Bounds for Best Fit Bin Packing in Random Order. Unrefereed research manuscript. Version and version-specific locator.

The family name is Shen; the given name is Sihan. The affiliation is the School of Mathematical Sciences, Shanghai Jiao Tong University, Shanghai, China. Use the versioned arXiv identifier for the preprint once available, and cite the exact Git revision for the accompanying code. This candidate has no assigned publication date, DOI or arXiv identifier.

For a proof, include the declaration, the same commit's `lean/` directory, toolchain and lockfile, and whether compiled dependencies were reused. For a calculation, include `computation/`, the command, Python version and whether you compared the Lean leaves with `--lean ../lean`. An audit of a later revision does not change the verification status of an earlier one.

If a `SHA256SUMS` manifest accompanies the distribution, retain it with the version record. From the unpacked root, before building, run `sha256sum -c SHA256SUMS` with GNU coreutils. Use the version record to identify the manifest itself. A successful check matches listed bytes, not authorship, proof validity or the absence of additional files. Line-ending conversion or a local PDF rebuild can change the hashes.
