# Exact arithmetic for the fixed batch

See §8 and Appendix G of the paper. Table 3 gives two comparison vectors, L and H. They are not packing instances. This script recomputes their mean permutation peaks and checks the numerical bounds used with them.

From this directory, use Python 3.10 or later:

```sh
python -B verify.py
python -B verify.py --lean ../lean
```

The first command needs only `verify.py` and the standard library. The second adds a read-only comparison with the supplied Lean sources. Paths are relative to the current working directory; quote paths containing spaces. Neither command uses the network, runs Lean, or checks proofs. A failed comparison exits nonzero, including under `python -O`.

## What is summed

A peak is the largest prefix sum, including the empty prefix, in a uniform permutation of labelled coordinates. For steps \((d,2,-2)\) with multiplicities \((a,b,c)\), put \(N=a+b+c\). The labelled Hunt–Dyson formula weights the positive part of each nonempty subset sum by \(1/(r\binom Nr)\), where \(r\) is the subset size. Grouping subsets by counts and clearing \(N!\) gives the numerator

\[
P=\sum_{\substack{0\le i\le a,\ 0\le j\le b,\ 0\le \ell\le c\\di+2j>2\ell}}
\binom ai\binom bj\binom c\ell
(di+2j-2\ell)(r-1)!(N-r)!,\qquad r=i+j+\ell.
\]

The script accumulates the binomial-weighted scores by cardinality before applying the factorials. The empty subset contributes zero. It prints the integer numerator and reduced mean; decimals are for display only. It also checks the integer parts of one million times the two means in Appendix G.2 (32030989 and 25944279). The following comparisons use integer cross-products.

| Vector | d | (a, b, c) | Positive triples | Mean (approx.) | Required inequality |
|---|---:|---|---:|---:|---|
| L | 3 | (13, 78, 86) | 54,002 | 32.0309896848 | \(25P_L\le801\cdot177!\) |
| H | 4 | (13, 72, 91) | 50,044 | 25.9442797715 | \(P_H\le26\cdot176!\) |

Each run first tests the summation against direct enumeration of permutations for both special steps and all multiplicities from zero through two (54 cases). Equal steps retain their label multiplicity.

## Remaining arithmetic

- Far branch: at \(p=1/41\) the drift term is \(25/28\). The slack at 78 is \(16307/2870000\) bins and its slope is positive.
- Near branch: the script checks the vector masses, leading-sum offsets and total bounds for the two modes using H. For L it prints seven rows, one for each \(78\le k\le84\), using \(J=\lceil k/6\rceil\) and the largest integer \(D\) with \(41D<2k\). The quantity checked is \(494/k+\max(0,52(J-1+D)/k-10)\).
- From 85, substitute \(J-1\le(k-1)/6\) and \(D<2k/41\). Both branches of the resulting maximum decrease with \(k\); their maximum at 85 is \(24092/3485\le173/25\).
- The scaled upper bounds are \(173/25+801/25-39=-1/25\) and \(9+26-39=-4\). Both meet the target \(-117/5000\), corresponding to the ratio \(29999/20000\).

## Optional source comparison

`--lean` takes the directory containing `BFAbsolute`. Under `BFAbsolute/Rank78/FixedBatchCertificate`, the script compares the expected imports and generated declaration lines against the files, skipping the generator preamble and ignoring blank lines and outer indentation. It checks both `fast_eq` and `certified` in every leaf. Each interval is half-open and uses the start and length in the declaration. There are 45 L blocks covering `[1,178)` and 44 H blocks covering `[1,177)`.

The script reconstructs the pairwise sums from the independently computed cardinalities, including intermediate operands, the root values, sum statements and bounds in `Small.lean` and `High.lean`. It expects this release's layout; reformatting may cause a mismatch. It does not interpret Lean syntax, inspect `Final.lean`, validate imports transitively, or establish the probabilistic and packing arguments. Source agreement is an arithmetic cross-check, not kernel verification.
