import BFAbsolute.Rank78

#check BFAbsolute.Rank78.sum_units_add_D
#check BFAbsolute.Rank78.strict_gate_round
#check BFAbsolute.Rank78.suffix_bill
#check BFAbsolute.Rank78.suffix_bill_of_low
#check BFAbsolute.Rank78.cutBill
#check BFAbsolute.Rank78.gate_bound
#check BFAbsolute.Rank78.light_opening_shape
#check BFAbsolute.Rank78.dust_crossing_unique
#check BFAbsolute.Rank78.two_marked_core_charge
#check BFAbsolute.Rank78.mean_Z_of_gate
#check BFAbsolute.Rank78.ratio_le_of_mean_Z
#check BFAbsolute.Rank78.clockOrder_permMean
#check BFAbsolute.Rank78.clock_prefix_iff_of_injective
#check BFAbsolute.Rank78.clockCollision_le
#check BFAbsolute.Rank78.clock_mean_le_with_collision
#check BFAbsolute.Rank78.le_of_mesh_errors
#check BFAbsolute.Rank78.card_aligned_cell
#check BFAbsolute.Rank78.opt_sub_D_le_marked
#check BFAbsolute.Rank78.sum_shortfall_le_prefix_fees
#check BFAbsolute.Rank78.clockRevealProductEquiv
#check BFAbsolute.Rank78.clockReveal_weighted_mean
#check BFAbsolute.Rank78.gate_bound_prospective
#check BFAbsolute.Rank78.nested_le_independent_of_nonpos
#check BFAbsolute.Rank78.nested_le_inflated_of_nonneg
#check BFAbsolute.Rank78.reverse_hinge_tail
#check BFAbsolute.Rank78.total_fee_middle
#check BFAbsolute.Rank78.total_fee_large
#check BFAbsolute.Rank78.mean_Z_le_on_clock
#check BFAbsolute.Rank78.mean_Z_le_of_aligned_clocks
#check BFAbsolute.Rank78.analytic_small_margin
#check BFAbsolute.Rank78.analytic_large_margin
#check BFAbsolute.Rank78.finite_large_margin
#check BFAbsolute.Rank78.exists_feeSupport
#check BFAbsolute.Rank78.uncharged_row_profile
#check BFAbsolute.Rank78.gateShift_nonneg
#check BFAbsolute.Rank78.scaled_feeAllowance_le
#check BFAbsolute.Rank78.reverseClockMax_pos_mean_le
#check BFAbsolute.Rank78.clockPivotFiber_failure_le_hinge
#print axioms BFAbsolute.Rank78.cutBill
#print axioms BFAbsolute.Rank78.gate_bound
#print axioms BFAbsolute.Rank78.light_opening_shape
#print axioms BFAbsolute.Rank78.dust_crossing_unique
#print axioms BFAbsolute.Rank78.two_marked_core_charge
#print axioms BFAbsolute.Rank78.mean_Z_of_gate
#print axioms BFAbsolute.Rank78.ratio_le_of_mean_Z
#print axioms BFAbsolute.Rank78.clockOrder_permMean
#print axioms BFAbsolute.Rank78.clockCollision_le
#print axioms BFAbsolute.Rank78.clock_mean_le_with_collision
#print axioms BFAbsolute.Rank78.card_aligned_cell
#print axioms BFAbsolute.Rank78.opt_sub_D_le_marked
#print axioms BFAbsolute.Rank78.sum_shortfall_le_prefix_fees
#print axioms BFAbsolute.Rank78.clockReveal_weighted_mean
#print axioms BFAbsolute.Rank78.gate_bound_prospective
#print axioms BFAbsolute.Rank78.reverse_hinge_tail
#print axioms BFAbsolute.Rank78.total_fee_middle
#print axioms BFAbsolute.Rank78.total_fee_large
#print axioms BFAbsolute.Rank78.mean_Z_le_on_clock
#print axioms BFAbsolute.Rank78.exists_feeSupport
#print axioms BFAbsolute.Rank78.uncharged_row_profile
#print axioms BFAbsolute.Rank78.clockPivotFiber_failure_le_hinge
#print axioms BFAbsolute.Rank78.reverseClockMax_pos_mean_le

#check BFAbsolute.Rank78.FixedBatchCertificate.small_sum
#check BFAbsolute.Rank78.FixedBatchCertificate.high_sum
#check BFAbsolute.Rank78.FixedBatchCertificate.small_bound
#check BFAbsolute.Rank78.FixedBatchCertificate.high_bound

example : ∀ k : ℕ, 78 ≤ k → BFShared.Up k ≤ (29999 / 20000 : ℝ) :=
  BFAbsolute.Rank78.up_from_78

#check @BFAbsolute.Rank78.up_from_78
#print axioms BFAbsolute.Rank78.up_from_78

-- Inventory only; the audited theorem does not depend on this command.
run_cmd do
  let env ← Lean.getEnv
  for name in env.header.moduleNames do
    Lean.logInfo m!"T78_CLOSURE {name}"
