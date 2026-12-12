import BFAsymptotic.BellmanLift

namespace BFAsymptotic.Bellman
open CycleLaw

private theorem class_average (f : Fin 6 → ℝ) :
    replicaLetterLaw.average (fun a => f (State.indexLetter a)) =
      (List.ofFn fun j : Fin 6 => (weight j : ℝ)*f j).sum/23 := by
  classical
  have hb (g : Bool → ℝ) : ∑ b, g b = g false + g true := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]; simp
  unfold average
  rw [tsum_fintype, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [replicaLetterLaw, hb, replicaProb, batchWeight, State.indexLetter]
  norm_num [weight, List.ofFn_succ, Finset.sum_const, mul_assoc, Fin.val_zero]
  rw [show (2 : Fin 5).succ = 3 by decide,
    show (2 : Fin 4).succ.succ = 4 by decide, show (2 : Fin 3).succ.succ.succ = 5 by decide]
  ring

noncomputable section
namespace State

def highH {D : Data} (s : State D) : ℝ := (highUpper : ℝ)*(5/4)^inventory s.physical.view

def highL {D : Data} (s : State D) : ℝ := (highLower : ℝ)-(rate : ℝ)*(23/3)*inventory s.physical.view

def H {D : Data} (s : State D) : ℝ :=
  if s.excess = 0 then min (D.row s.index).upper s.highH else s.highH

def L {D : Data} (s : State D) : ℝ :=
  if s.excess = 0 then max (D.row s.index).lower s.highL else s.highL

theorem one_le_highH {D : Data} (s : State D) : 1 ≤ s.highH := by
  have hp : 1 ≤ (5/4 : ℝ)^inventory s.physical.view := one_le_pow₀ (by norm_num)
  have hc : (1 : ℝ) ≤ (highUpper : ℝ) := by norm_num
  exact (one_mul (1 : ℝ)).symm.le.trans (mul_le_mul hc hp zero_le_one (zero_le_one.trans hc))

theorem one_le_H {D : Data} (V : Valid D) (s : State D) : 1 ≤ s.H := by
  have hp := s.one_le_highH
  have hc : (1 : ℝ) ≤ ((D.row s.index).upper : ℝ) := by exact_mod_cast (rowBounds D V s.bounded).1
  unfold H
  split <;> simp_all only [le_min_iff, and_self]

theorem H_le_high {D : Data} (s : State D) : s.H ≤ s.highH := by unfold H; split; exact min_le_right ..; rfl

theorem high_le_L {D : Data} (s : State D) : s.highL ≤ s.L := by unfold L; split; exact le_max_right ..; rfl

private theorem mixed_of_excess {D : Data} (s : State D) (hs : s.excess ≠ 0) : mAtom ∈ s.physical.view := by
  change mAtom ∈ (s.physical.view : EnvelopeStock)
  rw [s.bag]
  cases hx : s.excess with
  | zero => contradiction
  | succ k => exact Multiset.mem_cons_self _ _

private theorem inventory_of_bag {u v : List CoarseAtom} (h : (u : EnvelopeStock) = (v : EnvelopeStock)) :
    inventory u = inventory v := by
  unfold inventory
  exact (Multiset.coe_eq_coe.mp h).map inventoryUnit |>.sum_eq

theorem compare_dest {D : Data} (s : State D) :
    s.H ≤ (destUpper D (s.index,s.excess) : ℝ) ∧
      (destLower D (s.index,s.excess) : ℝ) ≤ s.L := by
  by_cases hx : s.excess = 0
  · simp only [H,L,destUpper,destLower,hx,if_pos]
    exact ⟨min_le_left ..,le_max_left ..⟩
  · have hi := inventory_of_bag (s.bag.trans (withExtra_bag s.excess _).symm)
    push_cast [destUpper, destLower, hx]
    simp only [H,L,hx,if_false,highH,highL,hi]
    constructor <;> norm_num

private theorem exp_high_step {D : Data} (V : Valid D) (s : State D) (h : mAtom ∈ s.physical.view) :
    (factor : ℝ)*replicaLetterLaw.average (fun a => (s.next V a).H) ≤ s.highH := by
  have hp := replica_high_one_step s.physical.view (fun a => (s.physical.next a).view)
    (reward s.physical) s.physical.next_coarse_and_reward h
  have hav := replicaLetterLaw.average_le (fun a => H_le_high (s.next V a)) Summable.of_finite Summable.of_finite
  have hc : (factor : ℝ) = 101/100 := by norm_num
  rw [hc]
  refine (mul_le_mul_of_nonneg_left hav (by norm_num)).trans ?_
  unfold highH at *
  change (101/100 : ℝ) * replicaLetterLaw.average (fun a => (highUpper : ℝ) * (5/4)^inventory (s.physical.next a).view) ≤ _
  unfold average
  simp_rw [mul_left_comm (replicaLetterLaw.weight _),tsum_mul_left]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hp (by norm_num)

private theorem exp_row_step {D : Data} (V : Valid D) (s : State D) (hx : s.excess = 0) :
    (factor : ℝ)*replicaLetterLaw.average (fun a => (s.next V a).H) ≤ (upperAt D s.index : ℝ) := by
  have hb (a : ReplicaType) : (s.next V a).H ≤ ((D.col s.index (indexLetter a)).upper : ℝ) := by
    have h := (s.next_normal V a hx).1
    exact (s.next V a).compare_dest.1.trans (by exact_mod_cast h)
  have hav := replicaLetterLaw.average_le hb Summable.of_finite Summable.of_finite
  refine (mul_le_mul_of_nonneg_left hav (by norm_num)).trans_eq ?_
  rw [class_average (fun j => ((D.col s.index j).upper : ℝ))]
  unfold upperAt
  push_cast
  congr 2
  simp

/-- Actual one-step exponential superpotential, including arbitrary excess
inventory and the transition back from the unbounded aggregation. -/
theorem exp_step {D : Data} (V : Valid D) (s : State D) (hs : s.index ≠ 0) :
    (factor : ℝ)*replicaLetterLaw.average (fun a => (s.next V a).H) ≤ s.H := by
  by_cases hx : s.excess = 0
  · have hh := (rowBounds D V s.bounded).2.2.2
    rw [if_neg hs] at hh
    have hr : (upperAt D s.index : ℝ) ≤ ((D.row s.index).upper : ℝ) := by exact_mod_cast hh.1
    have hrow := (exp_row_step V s hx).trans hr
    simp only [H,if_pos hx]
    apply le_min hrow
    by_cases hm : mAtom ∈ s.physical.view
    · exact exp_high_step V s hm
    · have he := s.bag; rw [hx] at he
      have hb : mAtom ∉ (D.row s.index).stock := by
        intro h
        apply hm
        change mAtom ∈ (s.physical.view : EnvelopeStock)
        rw [he]
        exact h
      have hr : ((D.row s.index).upper : ℝ) ≤ (highUpper : ℝ) := by
        exact_mod_cast ((rowBounds D V s.bounded).2.2.1 hb).1
      refine hrow.trans (hr.trans ?_)
      unfold highH
      exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  · simpa only [H,if_neg hx] using exp_high_step V s (mixed_of_excess s hx)

theorem exp_start {D : Data} (V : Valid D) :
    (factor : ℝ)*replicaLetterLaw.average (fun a => ((start D V).next V a).H) ≤ (startBound : ℝ) := by
  apply (exp_row_step V _ rfl).trans
  have h := (rowBounds D V V.nonempty).2.2.2
  rw [if_pos rfl] at h
  exact_mod_cast h.2.2

def net (s : ReplicaLift) (a : ReplicaType) : ℝ := (reward s a : ℝ)-(rate : ℝ)

private theorem average_sub_rate (f : ReplicaType → ℝ) :
    replicaLetterLaw.average (fun a => f a-(rate : ℝ)) = replicaLetterLaw.average f-(rate : ℝ) := by
  unfold average
  simp_rw [mul_sub]
  rw [Summable.tsum_sub Summable.of_finite Summable.of_finite, tsum_mul_right, replicaLetterLaw.total, one_mul]

private theorem lower_row_step {D : Data} (V : Valid D) (s : State D) (hx : s.excess = 0) :
    (lowerAt D s.index : ℝ) ≤ replicaLetterLaw.average (fun a => net s.physical a + (s.next V a).L) := by
  have hb (a : ReplicaType) : ((D.col s.index (indexLetter a)).lower : ℝ) ≤
      (reward s.physical a : ℝ)+(s.next V a).L := by
    have h := (s.next_normal V a hx).2
    have ht : ((D.col s.index (indexLetter a)).lower : ℝ) ≤
        (reward s.physical a : ℝ)+(destLower D ((s.next V a).index,(s.next V a).excess) : ℝ) := by
      rw [add_comm]; exact_mod_cast h
    exact ht.trans (add_le_add_left (s.next V a).compare_dest.2 _)
  have hba (a : ReplicaType) : ((D.col s.index (indexLetter a)).lower : ℝ)-(rate : ℝ) ≤
      net s.physical a+(s.next V a).L := by
    unfold net
    linarith only [hb a]
  refine le_trans ?_ (replicaLetterLaw.average_le hba Summable.of_finite Summable.of_finite)
  rw [average_sub_rate, class_average (fun j => ((D.col s.index j).lower : ℝ))]
  unfold lowerAt
  push_cast
  simp

private theorem lower_high_step {D : Data} (V : Valid D) (s : State D) (hm : mAtom ∈ s.physical.view) :
    s.highL ≤ replicaLetterLaw.average (fun a => net s.physical a+(s.next V a).L) := by
  let K : ℝ := (rate : ℝ)*(23/3)
  have hK : 0 ≤ K := by norm_num [K]
  have h := replica_high_additive_drift s.physical.view (fun a => (s.physical.next a).view)
    (reward s.physical) s.physical.next_coarse_and_reward hm
  let f (a : ReplicaType) : ℝ := ((highLower : ℝ)-(rate : ℝ))-K*inventory (s.physical.next a).view
  have hbound (a : ReplicaType) : f a ≤ net s.physical a+(s.next V a).L := by
    have h1 := (s.next V a).high_le_L
    unfold highL at h1
    change (highLower : ℝ)-K*inventory (s.physical.next a).view ≤ (s.next V a).L at h1
    have h0 : (0 : ℝ) ≤ reward s.physical a := Nat.cast_nonneg _
    unfold f net
    linarith only [h1,h0]
  refine le_trans ?_ (replicaLetterLaw.average_le hbound Summable.of_finite Summable.of_finite)
  have he : replicaLetterLaw.average f = (highLower : ℝ)-(rate : ℝ)-K*
      replicaLetterLaw.average (fun a => (inventory (s.physical.next a).view : ℝ)) := by
    unfold f average
    simp_rw [mul_sub, mul_left_comm (replicaLetterLaw.weight _) K]
    simp only [Summable.tsum_sub Summable.of_finite Summable.of_finite,tsum_mul_right,
      replicaLetterLaw.total,one_mul,tsum_mul_left]
  rw [he]
  change (highLower : ℝ)-K*inventory s.physical.view ≤ _
  have hc : K*(3/23) = (rate : ℝ) := by unfold K; ring
  have hd := mul_le_mul_of_nonneg_left h hK
  rw [mul_add,hc] at hd
  linarith only [hd]

/-- The lower potential is valid after an arbitrary cutoff at a nonempty
actual state. Its temporal error at a finite horizon is handled separately. -/
theorem lower_step {D : Data} (V : Valid D) (s : State D) (hs : s.index ≠ 0) :
    s.L ≤ replicaLetterLaw.average (fun a => net s.physical a+(s.next V a).L) := by
  by_cases hx : s.excess = 0
  · have hh := (rowBounds D V s.bounded).2.2.2
    rw [if_neg hs] at hh
    have hr : ((D.row s.index).lower : ℝ) ≤ (lowerAt D s.index : ℝ) := by exact_mod_cast hh.2
    have hrow := hr.trans (lower_row_step V s hx)
    simp only [L,if_pos hx]
    apply max_le hrow
    by_cases hm : mAtom ∈ s.physical.view
    · exact lower_high_step V s hm
    · have he := s.bag; rw [hx] at he
      have hb : mAtom ∉ (D.row s.index).stock := by
        intro h
        apply hm
        change mAtom ∈ (s.physical.view : EnvelopeStock)
        rw [he]
        exact h
      have hr' : (highLower : ℝ) ≤ ((D.row s.index).lower : ℝ) := by
        exact_mod_cast ((rowBounds D V s.bounded).2.2.1 hb).2
      refine le_trans ?_ (hr'.trans hrow)
      unfold highL
      exact sub_le_self _ (by positivity)
  · simpa only [L,if_neg hx] using lower_high_step V s (mixed_of_excess s hx)

end State
end
end BFAsymptotic.Bellman
