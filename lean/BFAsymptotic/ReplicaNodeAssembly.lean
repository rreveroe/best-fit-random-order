import BFAsymptotic.ReferenceNode
import BFAsymptotic.ArchivedInterpolation
import BFAsymptotic.ArchivedNodeSpec

namespace BFAsymptotic.Bellman
open TierKey CycleLaw

set_option maxRecDepth 4096

/-- The signed weights are applied to exact equalities, never to one-sided
node estimates. Only the resulting signed sum has a lower bound. -/
theorem cutoff_gap_of_certified_nodes (h : ∀ i < 22, ArchivedNodeProof i) :
    (258979/100000000000 : ℚ) <
      nodeAverage 22 3 256 replicaScale (fastSettlement Archive.lowLookup) rate := by
  obtain ⟨P,hdeg,hP⟩ := nodeAverage_degree (fun _ => replicaScale) (fastSettlement Archive.lowLookup) rate
  have hinterp := ArchivedArithmetic.weight_eval P hdeg
  have hv := hP 256 (by decide) le_rfl
  rw [Nat.cast_ofNat] at hv
  rw [hv] at hinterp
  have he : ((List.range 22).map (fun i => ArchivedArithmetic.weight i * P.eval (ArchivedArithmetic.node i))).sum =
      ((List.range 22).map ArchivedArithmetic.contribution).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hn : i < 22 := List.mem_range.mp hi
    have hk := hP (i+1) (by omega) (by omega)
    unfold ArchivedArithmetic.node
    rw [hk,show nodeAverage 22 3 (i+1) replicaScale (fastSettlement Archive.lowLookup) rate = _ from h i hn]
    rfl
  rw [he] at hinterp
  exact ArchivedArithmetic.archived_signed_gap.trans_eq hinterp.symm

/-- Transfer a strict rational cutoff bound through the single-settlement
lower estimate for the entire reference cycle. -/
theorem cycle_gap_of_cutoff_gap
    (h : (258979/100000000000 : ℚ) <
      nodeAverage 22 3 256 replicaScale (fastSettlement Archive.lowLookup) rate) :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (258979/100000000000 : ℝ) < q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) := by
  obtain ⟨q,hq,hcycle⟩ := reference_node_le_cycle
  have hc := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hc
  exact ⟨q,hq,hc.trans_le hcycle⟩

/-- Composition of the two comparison steps, with the exact nodes explicit. -/
theorem cycle_gap_of_certified_nodes (h : ∀ i < 22, ArchivedNodeProof i) :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (258979/100000000000 : ℝ) < q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) :=
  cycle_gap_of_cutoff_gap (cutoff_gap_of_certified_nodes h)

end BFAsymptotic.Bellman
