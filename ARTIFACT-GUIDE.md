# Guide to the finite calculations

Use [the paper](paper/main.pdf) for the mathematical tests and [THEOREM-TO-LEAN.md](THEOREM-TO-LEAN.md) for the theorem map. Paths beginning with BFAsymptotic or BFAbsolute are relative to [lean/](lean/). A module name below denotes the file of that name with extension `.lean` in the indicated directory. For Appendix G see [computation/README.md](computation/README.md).

## Appendix D: return-cycle certificate

Start at `BFAsymptotic.lean` and `BFAsymptotic/LowerStrict.lean`. The remaining modules in this section are in `BFAsymptotic/`. Three objects play different roles: the coarse rows bound the continuation, a single dictionary fixes the terminal payment, and a separate exact graph at each node computes the finite-horizon statistic. An independent implementation need not use the packed graph format.

### D.1: decode the coarse rows

In `BellmanArchive`, follow `data` to `record` and `records`. Use `decodeRow` and `decodeColumn` in `BellmanDecode`.

Rows and class columns are packed as nonnegative integers in base \(2^{64}\), least significant digit first. BellmanArchive stores 546 records in blocks of 14. Record \(i\) is at block \(\lfloor i/14\rfloor\), offset \(i\bmod14\); a record pairs the row word with six column words. The class order is \(Q-2,Q-1,Q+3,Q+6,A,D\), with weights \((3,3,1,1,10,5)\).

A row starts with the number of keys, then those keys, then the fractions \(H_i,L_i\). Each fraction is a signed numerator digit followed by a positive denominator digit. A signed digit decodes as \(2z\mapsto z\) or \(2z+1\mapsto-z-1\). The supplied row lengths are at most 12. The key codes are as follows:

| Coarse key | Code |
|---|---|
| Mixed, outer pair | 0, 1 respectively |
| Singleton of class \(j\) | \(2+j\) |
| Triple \(N_v\) | \(10+v\), with \(-2\le v\le6\) on active triples |
| Inner pair with class indices \(0\le j\le l<4\) | \(17+4j+l\) |

Each column contains two length-prefixed lists, each of length at most four, followed by fractions \(u_{ij},v_{ij}\). The lists suggest ordinary destinations and destinations with one mixed copy restored. A digit \(4l+f\) denotes row \(l\) with excess \(0\le f<4\). The decoder caps the lengths it reads at 12 and four respectively. A suggested index is useful only after checking its range, the actual multiset and the applicable inequalities. In particular the ordinary destination must pass both bounds for the same representation. The restored-copy search is for coverage at saturation, not another column estimate.

### D.1: check the witnesses

Read `rowOK`, `columnOK`, `moveOK` and `destOK` in `BellmanCertificate` alongside `EnvelopeEval`. The theorem `validated` in `BellmanVerified` applies the tests to the archive. Test every allowed outcome before averaging the six classes. Do not assign probabilities to unresolved choices.

Saturation means exactly eight mixed bins in the representative row. It is not a general row-length limit. The checks do not require a global upper bound of eight mixed bins per row. The excess counts copies added to the representative, not copies counted by the decoder.

- Ordinary list: require the correct multiset and either zero excess or a saturated destination row. For zero excess use the raw destination columns, even at saturation. For positive excess use the high functions on the full destination. Include the opening bit in the lower comparison.
- Restored-copy list: only for a saturated source, require a saturated destination row representing the outcome plus one mixed copy, even if the destination excess is zero. No column comparison is made here. For a source with positive excess \(e\), add \(e-1\) to this witness's excess. The two-bit field bounds the stored hint only.

See `BellmanLift` for the representation invariant `State.over` and the lifting step. In `BellmanPotential` the actual zero-excess potentials take the minimum of the row and high upper bounds and the maximum of the row and high lower bounds. Positive excess uses the high functions alone. Row zero is the unique empty row; its compulsory first step uses the start bound, not mixed-bin drift.

### D.1: reproduce the settlement

Use `coarseCode`, `fingerprint` and `fastSettleList` in `CoarseSettlement`, `lowDictionary` in `NodeLowArchive` and `lookupInt` in `NodeLowLookup`.

For the dictionary only, an inner pair with offsets \(u\le w\) has code \(17+9(u+2)+(w+2)\); use the preceding codes on all other atoms. Writing \(\gamma\) for this code, the lookup key is

\[
 \phi(s)=\sum_{b\in s}16^{\gamma(b)}
\]

with repetitions counted. In a NodeLowArchive word, the quotient by \(2^{64}\) is the key and the remainder is the signed digit for the value. Search the full half-open index range, comparing with the floor of its midpoint. A match returns the decoded integer. On a miss keep the half on the appropriate side excluding the midpoint. Return zero on an empty range or after eleven unsuccessful comparisons. The function \(f(s)\) in Appendix D.1 denotes this operation at key \(\phi(s)\). Below eight mixed bins the settlement is \(10^{-8}f(s)\); at or above eight use the high linear lower function of §6.2. The lookup at zero returns zero, and the lookup lower bound is checked row by row. Correctness does not require a unique code for all possible multisets or a proof that every proposed dictionary entry is needed.

In particular, `low_dictionary_valid` in `NodeLowVerified` compares the scaled lookup with the raw lower column on every row, including rows where settlement does not use the lookup. Below eight mixed bins the invariant forces zero excess. At or above eight the high payment is bounded by the zero-excess maximum and equals the positive-excess potential. See `fast_settlement_le_L` in `CoarseSettlement`.

### D.2: exact graph and key encoding

Use `NodeTable`, TierEval and `NodeStockEncoding`. The four inner offsets \((u_0,u_1,u_2,u_3)=(-2,-1,3,6)\) are followed in the alphabet by all \(A_i\), then all \(D_i\), in increasing order within each family. The total integer weight at node \(d\) is \(23d\). Initial and returned empty states have different flags. Preserve the exact layer information during the selection, and erase it only after a stop when the continuation no longer reads a letter.

| Exact key | Code |
|---|---|
| \(N_v, M_i\) | \(64+v,128+i\) |
| \(P_{u_j,u_l},P_i\) | \(384+4j+l,400+i\) |
| Inner singleton of class \(j\) | \(656+j\) |
| Outer singleton \(A_i,D_i\) | \(660+i,916+i\) |

In an exact inner pair the class indices are in insertion order. Sort its two offsets only when projecting to a coarse atom. Add one to each key code and read the list as digits in base 2048, first key least significant. Ranges are disjoint for \(-64\le v<64\), \(0\le i<256\); digits are nonzero and below 2048. Active triples have \(-2\le v\le6\). Sorting and terminal erasure preserve the ranges. For comparison of successors as integers, check the decoder length budget of 24, encoding equality, noninitial flag and opening bit. Repeated division then recovers exactly the intended list. The packed target and opening lists use bases equal to the row count and two respectively, least significant place for the first letter.

### D.3: layout of the node data

The graph parameters and integer shift below are for this artifact, not assumptions about BF. In Appendix D.3 take \(K=10^{15}\), \(M_0=2K\) and \(R_0=2^{288}\). The latter exceeds \((23\cdot22)^{22}(M_0+22S)\) for \(S=138\cdot10^8\). Compare precomputed moduli and geometric sums against their definitions. The stopping value is added once, not once per unused letter.

| Layer counts | Checked representation and entry modules |
|---|---|
| 1 | NodePilot, NodePilotData and IntegerNodeTable: 131 rows, six letters, 23 horizon slices including zero. |
| 2–5 | PackedNode2Cert through PackedNode5Cert, PackedNodeCheck and PackedClock: shifted nonnegative integers, one congruence per row. |
| 6–10 | CachedNode6Cert through CachedNode10Cert, NodeBoundaryArchive and NodeBoundaryCache: compare cached values with the dictionary including the shift and scaling. |
| 11–12 | CertifiedNodes11to12 and NodeFastCheck: compare encoded successor lists directly after establishing the range and length invariant. |
| 13–14 | CertifiedNode13 and CertifiedNode14, NodeGroupedStep and NodeGroupedFast: share a transition within an interval of layers. Substitute the actual layer before erasing any stopped successor. |
| 15–22 | CertifiedNode15 through CertifiedNode22, NodeSortedBudget, NodeSortedPick and BudgetedPackedClock. For 15 follow the imports via CachedNode15SortedCert. Row horizons may differ; the first compatible sorted key must respect the strict priority order. |

For cached entries compare the index and key, the shifted numerator and its range, and require fewer than eight mixed bins. For grouped transitions expand the full letter enumeration and verify every target and bit. Repeated target terms may be combined by adding integer weights, but the weighted opening sum is kept separately. Follow the imports from ReplicaCycleGain rather than inferring coverage from filenames. The mathematical justification for grouping, variable horizons and joins across index ranges stays in Appendix D.

### D.4: compare the roots and interpolate

At layer count \(d=1,\ldots,22\), read `rawNode` in `ArchivedArithmetic` at index \(d-1\). The tuple gives length, openings and terminal payment in that order. Compare the unshifted root numerator with

\[
 V_{22}(0)=S(23d)^{22}(\alpha_d-c\ell_d+\eta_d).
\]

The equality in `ArchivedNodeSpec` certifies the signed combination, not the three entries separately. Use `ArchivedInterpolation` for the signed functional. Multiply by the signed interpolation weight before rounding down in units of \(10^{-18}\), including for negative terms.

In `ReplicaCycleGain`, `archived_node_vector` collects all 22 equalities. Follow `NodeCoverage` and `ReplicaNodeAssembly` for the passage from the finite statistic (`replica_cutoff_gap`) to the complete first-return word (`cycle_gain_strict`). The composition argument is in `ReplicaRateAssembly`. Checking the printed endpoint sum alone does not check the node graphs.

## Appendix F: finite comparisons for the absolute bound

All files in this section are in `BFAbsolute/Head/`. Search for the declarations below rather than for the printed fractions alone.

### F.1: waiting tests

| Event | Counting definition | Count and probability theorems |
|---|---|---|
| E1 | `E1Count.lean`: `e1Count` | `E1CountRate.lean`: `e1Count_value`, `e1Rate_value` |
| E2 | `NumericsFull.lean`: `e2Count` | `NumericsFullRate.lean`: `e2Count_six`, `e2Rate_six` |
| E8 | `NumericsFullE8.lean`: `e8Count` | `NumericsFullE8Rate.lean`: `e8Count_eight`, `e8Rate_eight` |

Count labeled orders, dividing by \((2k)!\). Only E1 uses protection. For E8 the starting state `afterLarge` reuses the E2 transition that requires a medium next and clears the waiting slot. It does not consume a large label. Follow `e8Count_eq_compact` and `compact_eight_value` for the compressed count.

### F.2: comparison means

In `MajorizationLMNumeric.lean` follow `lmComparison_peak_mean_eq_binomial` to `lmBinomialMean`, then `lm_six_peak_mean` and `lm_eight_peak_mean`. The source divides the scores by 18 or 26 before taking the maximum. The paper factors out the same positive divisor. These are means, not event probabilities.

### F.3: barrier counts

In `Numerics.lean`, `count h a b c` is the paper's \(A_h(a,b,c)\); see `count_step` for the recurrence and `total` for the unrestricted count. In `NumericsRows.lean` inspect the barrier certificates and `row9` through `row14`. For the strict comparison use `NumericsStrong.lean`: the four integer arguments to `topRatio_lt_of_numbers` in `row9_strong` through `row14_strong` are \(k,u,T_k,D_k\), respectively. The combined statement is `rows9through14_strong`.

## Appendix G: the two peak bounds

Table 3 concerns the maximum prefix sum of a uniformly shuffled labelled vector, including the empty prefix. L and H are comparison vectors, not packing instances or ranges of optima. The largest size in the fixed batch selects the vector.

| Vector | Entries | Length N | Mean peak at most | Subset sizes and Lean leaves |
|---|---|---:|---:|---|
| L (at most 1/3) | 13 threes, 78 twos, 86 negative twos | 177 | 801/25 | `[1,178)`, 45 leaves |
| H (above 1/3) | 13 fours, 72 twos, 91 negative twos | 176 | 26 | `[1,177)`, 44 leaves |

From [computation/](computation/README.md), run `python -B verify.py` with Python 3.10 or newer. Only the standard library is needed. To compare the recomputed sums with the 89 Lean leaves, run `python -B verify.py --lean ../lean`. This reads source data, not proof objects. Neither command checks proofs.

To reproduce the arithmetic, let a, b, c count the entries of values d, 2, −2 respectively. For each choice of i, j, ℓ entries from these groups with r = i + j + ℓ positive, add the following term to the numerator P:

\[
 \binom ai\binom bj\binom c{\ell}
 \max(0,di+2j-2\ell)(r-1)!(N-r)!.
\]

The mean is P divided by N factorial. Compare integers directly: \(25P_L\le801\cdot177!\) and \(P_H\le26\cdot176!\).

The following declarations are in `BFAbsolute.Rank78.FixedBatch` under [BFAbsolute/Rank78/](lean/BFAbsolute/Rank78/):

- `peakFunctional_id_eq_subset_sum` in `FixedBatchHuntDyson.lean` gives the labelled subset formula. `Shape.peakFunctional_eq_numerator` in `FixedBatchPeakGrouping.lean` groups subsets by counts.
- `tripleNumerator_eq_block` in `FixedBatchPeakBlocks.lean` groups by r; `block_zero_card` handles zero separately.
- Each leaf checks an integer equality with `decide +kernel`. In `FixedBatchCertificateInterface.lean`, `RangeSum.of_fast` transfers the equality to ordinary binomial coefficients, and `RangeSum.append` joins adjacent intervals. The arguments after the table in `RangeSum` are start, length and sum, not start, end and sum.

See the [theorem map](THEOREM-TO-LEAN.md) for the two table roots and their use in Theorem 8.1.
