import BFAbsolute.Rank78.Augmentation
import BFAbsolute.Rank78.MarkedRank
import BFAbsolute.Rank78.FeeSmall
import BFAbsolute.Rank78.FeeTotals
import BFAbsolute.Rank78.FeeWeights

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Prefix

noncomputable section

/-- The three bounds on the total fees, as functions of the actual/anchor
OPT count and the zero-based pivot rank. All are in six-box units. -/
def feeAllowance (mode : FeeMode) (k j d : ℕ) : ℝ :=
  match mode with
  | .small => 2*((k : ℝ) + j + d)/3
  | .middle => ((k : ℝ) + 5*j)/3 + d
  | .large => 3*(j : ℝ) + 2*d

def selfAllowance : FeeMode → ℝ
  | .small => -(1/3)
  | .middle => 0
  | .large => 1

theorem ranked_total_fee (I : Instance) (j : Fin (markedLabels I).card) (hj : j.val ≤ opt I) :
    let x := I.size (markedRank I j).val
    (∑ a : Label I, fee x (I.size a)) ≤ feeAllowance (feeMode x) (opt I) j.val (D I) := by
  intro x
  have hx : IsMarked x := rank_label_marked I j
  have hw : (feeWeak I x Finset.univ).card ≤ j.val := weak_count_le_rank I j
  cases h : feeMode x with
  | small => exact total_fee_small I hx (feeMode_eq_small_iff.mp h) hw
  | middle => exact total_fee_middle I hx (feeMode_eq_middle_iff.mp h).1 (feeMode_eq_middle_iff.mp h).2 hj hw
  | large => exact total_fee_large I hx (feeMode_eq_large_iff.mp h).le hw

/-- Size-fixed support for the gate test. `prefix` is for arbitrary selectors
on the extended labels, not just selectors at prechosen or independent times. -/
structure FeeSupport (I : Instance) (j : Fin (markedLabels I).card) (f : Label I → Fin (opt I)) where
  weight : AugLabel f → ℝ
  box : ∀ i, -2 ≤ weight i ∧ weight i ≤ 2
  positive : ∑ i, Prefix.posPart (weight i) ≤ 2*(opt I : ℝ)
  total : ∑ i, weight i ≤ -(opt I : ℝ) + feeAllowance (feeMode (I.size (markedRank I j).val)) (opt I) j.val (D I)
  marked : ∀ a, IsMarked (I.size a) → weight (realLift f a) ≤ 1
  self : weight (realLift f (markedRank I j).val) ≤ selfAllowance (feeMode (I.size (markedRank I j).val))
  earlier : ∀ a : Fin (markedLabels I).card, a < j → feeMode (I.size (markedRank I j).val) ≠ .large →
    weight (realLift f (markedRank I a).val) ≤ 0
  prefix_le : ∀ sel : AugLabel f → Bool,
    (∑ a : Label I, if sel (realLift f a) then rawFeeWeight (I.size (markedRank I j).val) (I.size a) else 0) - 3*D I ≤
      ∑ i, if sel i then weight i else 0

/-- The actual fee test has a common finite vector bound with no assumed
geometric fee estimate. The completed rows retain zero of their deficits. -/
theorem exists_feeSupport (I : Instance) (j : Fin (markedLabels I).card) (hj : j.val ≤ opt I) :
    ∃ f : Label I → Fin (opt I), Nonempty (FeeSupport I j f) := by
  obtain ⟨f,hf⟩ := (opt_spec I).2.1
  let x := I.size (markedRank I j).val
  let e (a : Label I) := fee x (I.size a)
  let w := augWeights I f e (fun _ => 0)
  have hx : IsMarked x := rank_label_marked I j
  have hr : ∀ i, (0:ℕ) ≤ rowMissing f i := fun _ => Nat.zero_le _
  have hraw (a : Label I) : extraRaw I e a = rawFeeWeight x (I.size a) := rfl
  have hNeg (v : Fin (opt I)) : (∑ i : RowLabel f v, Prefix.negPart (extraRaw I e i.val)) +
      (∑ i : RowLabel f v, e i.val) ≤ 3 - ((0 : ℕ) : ℝ) := by
    rw [sum_rowLabel f v (fun a => Prefix.negPart (extraRaw I e a)), sum_rowLabel f v e,
      Nat.cast_zero, sub_zero]
    simpa only [hraw, e, Prefix.negPart, max_comm] using
      row_h_add_fee_le_three hx (Finset.univ.filter (fun a => f a = v)) (hf v)
  obtain ⟨hb, ht, hp⟩ := augWeights_profile I f hf e (fun _ => 0) hr
    (fun _ => fee_nonneg hx) (fun a => by rw [hraw]; exact rawFeeWeight_mem_Icc hx (I.size_pos a) (I.size_le_one a)) hNeg
  have hFrom (a : Label I) : w (realLift f a) ≤ rawFeeWeight x (I.size a) :=
    (augWeights_real_le I f e (fun _=>0) hr a).trans_eq (hraw a)
  refine ⟨f, ⟨⟨w, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · simpa only [Nat.cast_zero, Finset.sum_const_zero, mul_zero, add_zero] using hp
  · have h := ranked_total_fee I j hj
    change (∑ a : Label I, e a) ≤ _ at h
    simp only [Nat.cast_zero, Finset.sum_const_zero, mul_zero, add_zero] at ht
    change (∑ a, w a) = -(opt I : ℝ) + ∑ a : Label I, e a at ht
    rw [ht]
    exact add_le_add_left h (-(opt I : ℝ))
  · intro a ha
    exact (hFrom a).trans (rawFeeWeight_marked_le_one hx ha)
  · apply (hFrom _).trans
    change rawFeeWeight x x ≤ selfAllowance (feeMode x)
    cases h : feeMode x with
    | small => exact rawFeeWeight_self_small hx h
    | middle => exact rawFeeWeight_self_middle hx h
    | large => exact rawFeeWeight_self_large hx
  · intro a ha hn
    apply (hFrom _).trans
    have haM := rank_label_marked I a
    have ha' : I.size (markedRank I a).val ≤ x := earlier_size_le ha
    change feeMode x ≠ .large at hn
    cases h : feeMode x with
    | small => exact rawFeeWeight_lower_small h haM ha'
    | middle => exact rawFeeWeight_lower_middle hx h haM ha'
    | large => exact (hn h).elim
  · intro sel
    have h := augWeights_prefix I f hf e (fun _=>0) hr sel
    simpa only [hraw, Nat.cast_zero, Finset.sum_const_zero, mul_zero, sub_zero] using h

end

end BFAbsolute.Rank78
