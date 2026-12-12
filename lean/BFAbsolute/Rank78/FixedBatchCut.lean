import BFAbsolute.Rank78.CoreCover
import BFAbsolute.Rank78.FeeSupport

namespace BFAbsolute.Rank78.FixedBatch
open BFShared BFAbsolute.Cut

noncomputable section

def batchSize (k : ℕ) : ℕ := (k+5)/6

theorem batchSize_pos {k : ℕ} (hk : 78 ≤ k) : 0 < batchSize k := by
  unfold batchSize
  omega

theorem batchSize_le_marked (I : Instance) (hk : 78 ≤ opt I) (hd : 41*D I < 2*opt I) :
    batchSize (opt I) ≤ (markedLabels I).card := by
  have hstock := opt_sub_D_le_marked I
  unfold batchSize
  omega

/-- Zero-based rank of the last member, chosen before the permutation. -/
def lastRank (I : Instance) (hk : 78 ≤ opt I) (hd : 41*D I < 2*opt I) : Fin (markedLabels I).card :=
  ⟨batchSize (opt I)-1, by have := batchSize_pos hk; have := batchSize_le_marked I hk hd; omega⟩

def batchEmbedding (I : Instance) (j : Fin (markedLabels I).card) : Fin (j.val+1) ↪ Label I where
  toFun i := (markedRank I ⟨i.val, i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩).val
  inj' := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun r : Fin (markedLabels I).card => r.val) ((markedRank I).injective (Subtype.ext h))

def batch (I : Instance) (j : Fin (markedLabels I).card) : Finset (Label I) :=
  Finset.univ.map (batchEmbedding I j)

@[simp] theorem batch_card (I : Instance) (j : Fin (markedLabels I).card) : (batch I j).card = j.val+1 := by
  simp [batch]

theorem mem_batch_rank {I : Instance} {j : Fin (markedLabels I).card} {a : Label I}
    (ha : a ∈ batch I j) : ∃ r : Fin (markedLabels I).card, r ≤ j ∧ (markedRank I r).val = a := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ha
  exact ⟨⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩, Nat.le_of_lt_succ i.isLt, rfl⟩

theorem batch_marked (I : Instance) (j : Fin (markedLabels I).card) : MarkedSet I (batch I j) := by
  intro a ha
  obtain ⟨r,_,rfl⟩ := mem_batch_rank ha
  exact rank_label_marked I r

theorem batch_size_le {I : Instance} {j : Fin (markedLabels I).card} {a : Label I}
    (ha : a ∈ batch I j) : I.size a ≤ I.size (markedRank I j).val := by
  obtain ⟨r,hr,rfl⟩ := mem_batch_rank ha
  exact markedRank_monotone I hr

theorem batch_weight_small {I : Instance} {j : Fin (markedLabels I).card} {f : Label I → Fin (opt I)}
    (W : FeeSupport I j f) (hf : feeMode (I.size (markedRank I j).val) = .small)
    {a : Label I} (ha : a ∈ batch I j) : W.weight (realLift f a) ≤ 0 := by
  obtain ⟨r,hr,rfl⟩ := mem_batch_rank ha
  rcases lt_or_eq_of_le hr with hr' | rfl
  · exact W.earlier r hr' (by simp [hf])
  · have hs := W.self
    rw [hf] at hs
    exact hs.trans (by norm_num [selfAllowance])

theorem batch_weight_le_one {I : Instance} {j : Fin (markedLabels I).card} {f : Label I → Fin (opt I)}
    (W : FeeSupport I j f) {a : Label I} (ha : a ∈ batch I j) : W.weight (realLift f a) ≤ 1 :=
  W.marked a (batch_marked I j a ha)

private theorem five_add_exception_ge_six (x : ℝ) : (6 : ℝ) ≤ 5+exceptionFee x := by
  unfold exceptionFee
  split <;> norm_num

/-- A single actual physical prefix suffices, even though the fee schedule
and all prepaid labels were fixed before drawing the order. -/
theorem cut_bill_fixed_fee (I : Instance) (π : Order I) {A : Finset (Label I)} {x : ℝ}
    (hA : MarkedSet I A) (hx : IsMarked x) (hsize : ∀ a ∈ A, I.size a ≤ x) :
    ∃ t ≤ I.n, (Z I π : ℝ)+3*A.card ≤
      5+exceptionFee x+X I π t+(∑ a ∈ positions I t, fee x (I.size (π a)))+3*(arrivals I π A t).card := by
  let B := cutBill I π hA
  have hC := five_add_exception_ge_six x
  by_cases hzero : cutTime I π A = 0
  · refine ⟨0,Nat.zero_le _,?_⟩
    have he := B.empty hzero
    simp only [X,prefixScore,arrivals,positions,Nat.not_lt_zero,Finset.filter_false,
      Finset.filter_empty,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,add_zero]
    linarith only [he,hC]
  obtain ⟨j,hj,hu,hl⟩ := cutTime_witness I π A hzero
  refine ⟨j.val+1,j.isLt,?_⟩
  rcases ordinary_or_marked_of_zero hu with ho | hm
  · have he := B.ordinary j hj ho
    have hf : 0 ≤ ∑ a ∈ positions I (j.val+1), fee x (I.size (π a)) :=
      Finset.sum_nonneg (fun _ _ => fee_nonneg hx)
    linarith only [he,hC,hf]
  · have he := B.marked j hj hm
    have hf := actual_other_fee_le_of_size_le I π j hx (hsize _ hm) hl
    have he' := two_width_le_exceptionFee hx
    linarith only [he,hf,he']

end
end BFAbsolute.Rank78.FixedBatch
