import BFAsymptotic.BellmanClock
import BFAsymptotic.BellmanVerified
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BFAsymptotic
open CycleLaw LiveLayerBox

abbrev ReplicaReturn := ReturnWord sizeOfType (minItem replicaScale)

/-- The actual positive first-return law for the fixed 256-layer instance's
independent reference arrivals. The exponential sum is over complete words. -/
theorem replica_complete_return_moment :
    ∃ q : CycleLaw ReplicaReturn,
      (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      Summable (fun u => q.weight u * (101/100 : ℝ)^u.val.length) ∧
      q.average (fun u => (101/100 : ℝ)^u.val.length) ≤ 12227752759/11500000000 :=
  Bellman.complete_reference_moment Bellman.Archive.validated

/-- Exponential moments, mean length and integrability in the interfaces
used by the independent renewal transfer. -/
theorem replica_reference_return :
    ∃ q : CycleLaw ReplicaReturn,
      (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      Summable (fun u => q.weight u * Real.exp (Real.log (101/100) * returnTime u)) ∧
      q.average (fun u => Real.exp (Real.log (101/100) * returnTime u)) ≤ 12227752759/11500000000 ∧
      Summable (fun u => q.weight u * returnTime u) ∧
      1 ≤ q.average returnTime ∧ q.average returnTime ≤ 727752759/115000000 ∧
      q.average returnTime < 633/100 := by
  obtain ⟨q,hq,hm,hmle⟩ := replica_complete_return_moment
  have hpower (u : ReplicaReturn) : Real.exp (Real.log (101/100) * returnTime u) = (101/100 : ℝ)^u.val.length := by
    unfold returnTime
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 101/100)]
  have ht (u : ReplicaReturn) : 1+returnTime u/100 ≤ (101/100 : ℝ)^u.val.length := by
    have h := one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 101/100) u.val.length
    unfold returnTime
    convert h using 1; ring
  have hsum : Summable (fun u => q.weight u * returnTime u) := by
    apply Summable.of_nonneg_of_le (fun u => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)) _ (hm.mul_left 100)
    intro u
    have hi := mul_le_mul_of_nonneg_left (ht u) (q.nonneg u)
    change q.weight u * returnTime u ≤ _
    nlinarith only [hi,q.nonneg u]
  have hb := q.average_le ht (by
    have hs (u : ReplicaReturn) : q.weight u * (1+returnTime u/100) =
        q.weight u+(q.weight u*returnTime u)*(100:ℝ)⁻¹ := by ring
    simp_rw [hs]
    exact q.summable.add (hsum.mul_right _)) hm
  have he : q.average (fun u => 1+returnTime u/100) = 1+q.average returnTime/100 := by
    unfold average
    have hs (u : ReplicaReturn) : q.weight u * (1+returnTime u/100) =
        q.weight u+(q.weight u*returnTime u)*(100:ℝ)⁻¹ := by ring
    simp_rw [hs]
    rw [Summable.tsum_add q.summable (hsum.mul_right _),q.total,tsum_mul_right, ← div_eq_mul_inv]
  rw [he] at hb
  have hh : q.average returnTime ≤ 727752759/115000000 := by linarith only [hb,hmle]
  have hl : 1 ≤ q.average returnTime := by
    rw [← q.average_const 1]
    exact q.average_le return_time_one_le (q.summable.mul_right _) hsum
  exact ⟨q,hq,by simpa only [hpower] using hm,by simpa only [hpower] using hmle,hsum,hl,hh,hh.trans_lt (by norm_num)⟩

end BFAsymptotic
