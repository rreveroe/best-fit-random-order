# From the paper to the Lean proofs

Use the section numbers in [the paper](paper/main.pdf) or the theorem labels in [its TeX sources](paper/main.tex). All `.lean` paths below start at [lean/](lean/), beside `lakefile.toml`. The import roots are `BFShared`, `BFAsymptotic`, `BFAbsolute.Rank78` and `BFAbsolute`. File names locate definitions; the dotted names are the declarations to inspect with `#check` or `#print`.

## Main results

| Paper | Statement | Declaration and source |
|---|---|---|
| Theorem 1.1, `thm:upper` | For every instance, \(\mathbb E B\le 4k/3+8000k^{9/10}\); hence \(\rho_\infty\le 4/3\). | `BFAsymptotic.expected_bins_uniform_upper` and `BFAsymptotic.upper` in [Upper.lean](lean/BFAsymptotic/Upper.lean) |
| Theorem 1.2, `thm:lower` | The replica family has optimum \(1792m\) and limiting ratio above \(7/6\); hence \(7/6<\rho_\infty\). | `BFAsymptotic.lower_strict` in [LowerStrict.lean](lean/BFAsymptotic/LowerStrict.lean) states the last inequality. The witness, convergence and strict comparison are separate; see Sections 5–6 below. |
| Theorem 8.1, `thm:threshold` | \(\mathrm{Up}_k\le 29999/20000\) for every \(k\ge78\). | `BFAbsolute.Rank78.up_from_78` in [Final.lean](lean/BFAbsolute/Rank78/FixedBatchCertificate/Final.lean), exported by [BFAbsolute.Rank78](lean/BFAbsolute/Rank78.lean). |
| Theorem 9.1, `thm:absolute` | \(R\le34/21\). | `BFAbsolute.global_upper` in [CertifiedGlobal.lean](lean/BFAbsolute/Splice/CertifiedGlobal.lean) |
| Earlier independent result | \(\mathrm{Up}_k\le149999/100000\) for every \(k\ge149\). | `BFAbsolute.up_from_149` in [Tail149.lean](lean/BFAbsolute/Cert/Tail149.lean). Neither a proof of Theorem 8.1 nor a premise of Theorem 9.1. |

## Section 2: model and probability

- `BFShared/Run.lean`: `BFShared.Instance` has a positive number of labels, with real sizes in \((0,1]\). `BFShared.Order` is a permutation of labels, mapping position to arrival. `BFShared.target` takes the first maximum feasible load in opening order, allowing exact fits. `BFShared.runFrom` folds the update over sizes from a list of loads; `BFShared.bins` counts bins from empty. See `BFShared.pair_load_gt_one` in `BFShared/Pair.lean` for separation.
- `BFShared/Opt.lean`: `BFShared.Feasible` assigns all labels to capacity-one rows; `BFShared.opt` minimizes the row count. `BFShared.volume_le_opt` bounds the total size.
- `BFShared/Mean.lean`: `BFShared.permMean` sums over all label permutations and divides by their cardinality, \(n!\). `BFShared.expectedBins` averages the bin count and `BFShared.ratio` divides by the fixed optimum. Equal sizes do not merge labels. `BFShared.project_fiber_card` in `BFShared/Projection.lean` gives \(n!/s!\) lifts of each ordering of a fixed set of \(s\) labels.
- `BFShared/Ratio.lean`: `BFShared.Up` takes the supremum of these ratios at fixed positive optimum, with value zero at index zero. `BFShared.R` takes the supremum over positive layers; `BFShared.rhoInf` takes the limsup at infinity. Independent sampling in the proofs does not change the law in these definitions.

## Sections 3–4 and Appendices A–B: uniform upper bound

| Proof step | Lean entry points |
|---|---|
| Restricted offline cost and sample excess | `BFAsymptotic.restrictedCost` and `BFAsymptotic.quarter_core_restricted_cost_le_opt` in `BFAsymptotic/RestrictedBudget.lean`. `BFAsymptotic.prefix_block_budget_excess` in `BFAsymptotic/TemplateBlockBudget.lean` treats a uniform prefix, with the positive part inside the mean. The paper uses the equivalent law at fixed positions. |
| Core clock and residual space | `BFAsymptotic.few_core_mean` in `BFAsymptotic/ThresholdFewCore.lean` handles the sparse case. `BFAsymptotic.high_bucket_survives` in `BFAsymptotic/ThresholdHighBucket.lean` supplies an untouched bin for each continuation; `BFAsymptotic.low_block_alternative` in `BFAsymptotic/ThresholdLowInventory.lean` handles low inventory. |
| Selected suffix | `BFAsymptotic.CoreCalendar.all_suffix_cost` in `BFAsymptotic/ThresholdActualSuffix.lean` allows a selector depending on the order. `BFAsymptotic.CoreCalendar.complement_path` in `BFAsymptotic/ThresholdFinalCut.lean` combines costs on the same path. `BFAsymptotic.large_core_mean_unscaled` in `BFAsymptotic/ThresholdComplementMean.lean` averages before `BFAsymptotic.final_scale` in `BFAsymptotic/ThresholdFinalScale.lean`. These threshold files concern Section 3, not Section 8. |
| Slots and candidate pairs | `BFAsymptotic.warm_accounting` in `BFAsymptotic/WarmBook.lean`; `BFAsymptotic.warm_target_tight_in_pool` in `BFAsymptotic/WarmSlotMatching.lean`; `BFAsymptotic.WarmClock.virtual_joint_clock_charge` in `BFAsymptotic/WarmJointTrials.lean`. |
| Transfer and warm start | `BFAsymptotic.WarmClock.BlockWindow.full_block_wor` in `BFAsymptotic/WarmFullBlockMean.lean` handles sampling without replacement. `BFAsymptotic.warm_new_bins` in `BFAsymptotic/WarmNewBins.lean` is the warm-start estimate stated in Section 3 and proved in Section 4: a causal policy, arbitrary valid initial loads, and only new openings charged. |

## Sections 5–6 and Appendices C–D: lower bound

`BFAsymptotic.replica_opt` in `BFAsymptotic/Replica.lean` treats every positive copy count. In `BFAsymptotic/ReplicaRateAssembly.lean`, `BFAsymptotic.replicaSequence` uses \(m=j+1\). `BFAsymptotic.replica_mean_and_ratio_limit` gives both the independent opening rate and the limit for fixed composition, which is \(23/7\) times that rate. For conditioning see `BFAsymptotic.fixed_composition_transfer` in `BFAsymptotic/FixedTransfer.lean`. The independent law is a reference law, not a renewal assumption about the shuffled batch.

The two parts of the gain proposition are proved separately. `BFAsymptotic.replica_complete_return_moment` in `BFAsymptotic/ReplicaReturnMoment.lean` bounds the exponential moment of the complete first return. `BFAsymptotic.Bellman.cycle_gain_strict` below bounds the mean of \(G-(49/138)T\). In `BFAsymptotic/ReplicaRateAssembly.lean`, `BFAsymptotic.lower_of_replica_cycle_excess` identifies the cycle laws by their word weights, derives the strict rate comparison and applies `BFAsymptotic.replica_limit_le_rho`.

### Appendix D: what the certificate checks

1. `BFAsymptotic.Bellman.Archive.validated` in `BFAsymptotic/BellmanVerified.lean` checks the coarse Bellman data. `BFAsymptotic.Bellman.State.lower_step` in `BFAsymptotic/BellmanPotential.lean` applies away from the initial row. `BFAsymptotic.Bellman.Archive.low_dictionary_valid` in `BFAsymptotic/NodeLowVerified.lean` checks the direction of the lookup bound on every archived row.
2. The exact layered calculation is distinct from the coarse rows. See `BFAsymptotic.TierKey.eval_refines` in `BFAsymptotic/TierEval.lean`. `BFAsymptotic.Bellman.ArchivedNodeProof` in `BFAsymptotic/ArchivedNodeSpec.lean` requires equality to the signed combination of openings, length and settlement, not three separate equalities. Archive index \(i\) means \(i+1\) layers.
3. `BFAsymptotic.TierKey.nodeAverage_degree` in `BFAsymptotic/CutoffLaw.lean` bounds the degree in reciprocal layer count by 21. `BFAsymptotic.ArchivedArithmetic.weight_eval` in `BFAsymptotic/ArchivedInterpolation.lean` evaluates at \(1/256\) using 22 nodes.
4. In `BFAsymptotic/ReplicaCycleGain.lean`, `BFAsymptotic.Bellman.archived_node_vector` covers all 22 indices. `BFAsymptotic.Bellman.replica_cutoff_gap` concerns the finite rational statistic. `BFAsymptotic.Bellman.cycle_gain_strict` transfers the strict lower bound \(258979/10^{11}\) to the complete cycle. See [the artifact guide](ARTIFACT-GUIDE.md) for data layout.

## Sections 7–8: price cuts and the finite threshold

- `BFAbsolute.Cut.totalPrice_le` in `BFAbsolute/Cut/Price.lean` and `BFAbsolute.Cut.balance` in `BFAbsolute/Cut/Balance.lean` give the price budget and cut accounting. `BFAbsolute.Cut.plain_return` in `BFAbsolute/Cut/Return.lean` states the ordinary per-order inequality, not the entire refill lemma with its witness.
- `BFAbsolute.Prefix.hunt_dyson_subsets` in `BFAbsolute/Prefix/Subsets.lean` expresses the expected maximum by uniform subset sums. `BFAbsolute/Prefix/Drift.lean` contains `BFAbsolute.Prefix.clipped_drift`, `BFAbsolute.Head.large_opt` (the bound \(3k/2+7/4\) for every instance) and `BFAbsolute.Head.large_opt_ratio` (the consequence for \(k\ge15\)).

### Section 8 and Appendix G: the fixed batch

Files below are in [BFAbsolute/Rank78/](lean/BFAbsolute/Rank78/). Names beginning with `FixedBatch.` or `FixedBatchCertificate.` are relative to `BFAbsolute.Rank78`. Write D for twice the price deficit. Other unqualified declarations in this subsection are in `BFAbsolute.Rank78`.

1. If 2k ≤ 41D, `FixedBatch.ratio_far` in `FixedBatchFar.lean` applies clipped drift with reserve fraction 1/41. This branch needs no table.
2. Otherwise choose the smallest J = ⌈k/6⌉ marks before shuffling, breaking ties by label. For Lemma 8.2 see `cutBill` in [LastCut](lean/BFAbsolute/Rank78/LastCut.lean). Section 8.3 uses the largest selected size x even if a smaller member causes the cut. See `actual_other_fee_le_of_size_le` in [CoreCover](lean/BFAbsolute/Rank78/CoreCover.lean) and `FixedBatch.cut_bill_fixed_fee` in `FixedBatchCut.lean`. For Lemma 8.3 see `exists_feeSupport` in [FeeSupport](lean/BFAbsolute/Rank78/FeeSupport.lean). In Section 8.4, `projected_prefix_selector` in `RetainedPeakProjection.lean` and `FixedBatch.augmented_bill` in `FixedBatchProjection.lean` use the same prefix for fees and batch membership. Auxiliary labels carry scores only; Best Fit sees the projected real order.
3. Scale scores by 78/k and cap the batch bonus at 39/J per selected label (`FixedBatchScale.lean`). Appendix G.1 compares mean peaks directly by choosing maximizing prefixes. Lean uses the general monotone symmetric convex comparison in `fixedBatch_peak_le_of_weakMajor`. In `FixedBatchMajor.lean`, `BFAbsolute.Rank78.fixedBatchSmall_peak_le` and `BFAbsolute.Rank78.fixedBatchHigh_peak_le` compare the mean peak with L (plus an allowance) or H. See `FixedBatch.small_charge_and_bump` in `FixedBatchMargins.lean` for the L allowance.
4. `FixedBatch.ratio_from_78_of_two_peaks` in `FixedBatchMain.lean` combines both branches on the original instance. In `FixedBatchAssembly.lean`, `FixedBatch.up_from_78_of_two_peaks` passes to the exact OPT layer; `FixedBatch.up_from_78_of_integer_tables` reduces the peak bounds to integer arithmetic. Neither step assumes monotonicity of `BFShared.Up`.
5. [Appendix G certificates](ARTIFACT-GUIDE.md) supply `FixedBatchCertificate.small_sum` and `FixedBatchCertificate.small_bound` in [Small.lean](lean/BFAbsolute/Rank78/FixedBatchCertificate/Small.lean), and `FixedBatchCertificate.high_sum` and `FixedBatchCertificate.high_bound` in [High.lean](lean/BFAbsolute/Rank78/FixedBatchCertificate/High.lean). The final theorem has no table premises. The root also exports older clock and gate lemmas; they are not additional hypotheses.

### Supplementary 149-bin bound

Earlier proof: `BFAbsolute.Cert.CellArithmetic.up_from_149_of_certified_rows` in `BFAbsolute/Cert/CertifiedTail.lean` requires `BFAbsolute.Cert.CellArithmetic.AllRowsOK`. `BFAbsolute.Cert.TailRows.bands149` in `BFAbsolute/Cert/TailRows/RouteBAll.lean` supplies it. This different certificate gives neither the new cutoff nor the stronger margin.

## Section 9 and Appendices E–F: absolute bound

The paper cites the deterministic Dósa–Sgall cap. Lean proves it as `BFAbsolute.External.dosa_sgall` in `BFAbsolute/Splice/CertifiedGlobal.lean`; despite the namespace, it is not an axiom. It discharges the hypothesis of `BFAbsolute.global_upper_of_cap` in `BFAbsolute/Splice/HeadCap.lean`. The proof uses Section 7 and small layers, not either finite threshold.

| Layer or comparison | Lean entry points |
|---|---|
| Three bins, Appendix E | `BFAbsolute.ThreeBins.threeBins` in `BFAbsolute/Head/ThreeBinsReversal.lean` gives the expected count bound \(24/5\). |
| Circle and nonfull price | `BFAbsolute.Head.Pivot.pivot_good` in `BFAbsolute/Head/PivotProbability.lean` treats a positive number of negative steps. See `BFAbsolute.Head.nonfull_six_eight` in `BFAbsolute/Head/Nonfull.lean`. |
| Full price and convex comparison | `BFAbsolute.Head.peakFunctional_le_of_row_fibers` in `BFAbsolute/Head/MajorizationPeak.lean`; `BFAbsolute.Head.full_six_ratio` in `BFAbsolute/Splice/HeadCap.lean`; `BFAbsolute.Head.full_eight_ratio` in `BFAbsolute/Head/FullEight.lean`. |
| Appendix F.1: waiting tests | The exact rates for \(E_1,E_2,E_8\), respectively, are `BFAbsolute.Head.E1Count.e1Rate_value` in `BFAbsolute/Head/E1CountRate.lean`, `BFAbsolute.Head.NumericsFull.e2Rate_six` in `BFAbsolute/Head/NumericsFullRate.lean` and `BFAbsolute.Head.NumericsFull.Eight.e8Rate_eight` in `BFAbsolute/Head/NumericsFullE8Rate.lean`. Lean separates the three counts rather than requiring the paper's common recurrence. |
| Appendix F.2: means | `BFAbsolute.Head.lm_six_peak_mean` and `BFAbsolute.Head.lm_eight_peak_mean` in `BFAbsolute/Head/MajorizationLMNumeric.lean` incorporate the divisors 18 and 26 in the scores. These are comparison means, not event probabilities. |
| Appendix F.3: barriers | `BFAbsolute.Head.Numerics.sumTail_eq_excess` in `BFAbsolute/Head/Numerics.lean` identifies the excess statistic. `BFAbsolute.Head.Numerics.labelled_rows9through14_strong` in `BFAbsolute/Head/NumericsStrong.lean` concerns the labelled comparison population. `BFAbsolute.Head.ratio_nine_through_fourteen` in `BFAbsolute/Head/NumericsDeck.lean` applies it to actual instances given the cap. |

## Checking the statements

See the [build and audit commands](LEAN.md) and [scope of the recorded checks](VERIFICATION.md). The main table separates the paper statements from the particular declarations printed by the audits.
