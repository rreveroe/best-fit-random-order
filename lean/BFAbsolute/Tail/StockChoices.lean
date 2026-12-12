import BFAbsolute.Tail.StockRows
import BFAbsolute.Tail.PrefixSquares

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

structure PairInventory (I : Instance) (f : Assignment I) where
  labels : ∀ j : ↥(ltRows f), PairLabels I f j.val
  cut : RankCut (↥(ltRows f)) (fun j => I.size (labels j).big) (ltRank (ltRows f).card) (2 / 3)

structure TripleInventory (I : Instance) (f : Assignment I) where
  labels : ∀ j : ↥(tttRows f), TripleLabels I f j.val
  cut : RankCut (↥(tttRows f)) (fun j => I.size (labels j).mid) (halfUp (tttRows f).card) (1 / 3)
  narrow : Finset (↥(tttRows f))
  narrow_count : narrow.card = halfUp (tttRows f).card
  narrow_hi : narrow ⊆ cut.high

def pairInventory (I : Instance) (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1) : PairInventory I f := by
  let labels := fun j => Classical.choice (pair_labels f hf j)
  refine ⟨labels, rankCut (fun j => I.size (labels j).big) (ltRank (ltRows f).card) (2 / 3) ?_ ?_⟩
  · rw [Fintype.card_coe]
    exact (ltRank_bounds _).1
  · rw [Fintype.card_coe]
    exact ltRank_pos

def tripleInventory (I : Instance) (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1) : TripleInventory I f := by
  classical
  let labels := fun j => Classical.choice (triple_labels f hf j)
  let Q := rankCut (fun j => I.size (labels j).mid) (halfUp (tttRows f).card) (1 / 3)
    (by rw [Fintype.card_coe]; exact (halfUp_bounds _).1) (by rw [Fintype.card_coe]; exact halfUp_pos)
  have h : halfUp (tttRows f).card ≤ Q.high.card := by
    by_cases ht : 0 < (tttRows f).card
    · rw [Q.high_count (by rwa [Fintype.card_coe]), Fintype.card_coe]
      exact (halfUp_bounds _).2.2.2
    · have h0 : (tttRows f).card = 0 := by omega
      simp [h0, halfUp]
  let e := Finset.le_card_iff_exists_subset_card.mp h
  exact ⟨labels, Q, Classical.choose e, (Classical.choose_spec e).2, (Classical.choose_spec e).1⟩

abbrev PairInventory.u {I : Instance} {f : Assignment I} (a : PairInventory I f) : ℝ := a.cut.threshold

def TripleInventory.m {I : Instance} {f : Assignment I} (a : TripleInventory I f) : ℝ := max (1 / 3) a.cut.threshold

theorem PairInventory.u_bounds {I : Instance} {f : Assignment I} (a : PairInventory I f) : 1 / 2 < a.u ∧ a.u < 3 / 4 := by
  by_cases h : 0 < Fintype.card (↥(ltRows f))
  · obtain ⟨j, hj⟩ := a.cut.nonempty_threshold h
    dsimp only [PairInventory.u]
    rw [hj]
    exact ⟨(a.labels j).big_size, pair_size_lt_three_quarters (a.labels j)⟩
  · have h0 : Fintype.card (↥(ltRows f)) = 0 := by omega
    dsimp only [PairInventory.u]
    rw [a.cut.empty_threshold h0]
    norm_num

theorem TripleInventory.m_bounds {I : Instance} {f : Assignment I} (a : TripleInventory I f) : 1 / 3 ≤ a.m ∧ a.m < 3 / 8 := by
  refine ⟨le_max_left _ _, ?_⟩
  unfold m
  by_cases h : 0 < Fintype.card (↥(tttRows f))
  · obtain ⟨j, hj⟩ := a.cut.nonempty_threshold h
    rw [hj]
    exact max_lt (by norm_num) (triple_mid_lt_three_eighths (a.labels j))
  · have h0 : Fintype.card (↥(tttRows f)) = 0 := by omega
    rw [a.cut.empty_threshold h0]
    norm_num

theorem TripleInventory.mid_le_m {I : Instance} {f : Assignment I} (a : TripleInventory I f)
    {j : ↥(tttRows f)} (hj : j ∈ a.cut.low) : I.size (a.labels j).mid ≤ a.m :=
  (a.cut.low_bound j hj).trans (le_max_right _ _)

theorem TripleInventory.narrow_size {I : Instance} {f : Assignment I} (a : TripleInventory I f)
    {j : ↥(tttRows f)} (hj : j ∈ a.narrow) : I.size (a.labels j).lo ≤ 1 - 2 * a.m := by
  by_cases hm : (1 / 3 : ℝ) ≤ a.cut.threshold
  · unfold m
    rw [max_eq_right hm]
    exact triple_min_le_complement (a.labels j) (a.cut.high_bound j (a.narrow_hi hj))
  · have hm' : a.m = 1 / 3 := max_eq_left (le_of_not_ge hm)
    rw [hm']
    linarith only [triple_min_le_third (a.labels j)]

theorem TripleInventory.mid_high {I : Instance} {f : Assignment I} (a : TripleInventory I f)
    {j : ↥(tttRows f)} (hj : j ∈ a.cut.high) (hm : 1 / 3 < a.m) : 1 / 3 < I.size (a.labels j).mid := by
  have he : a.m = a.cut.threshold := max_eq_right (by
    by_contra! h
    exact hm.ne' (max_eq_left h.le))
  exact (he ▸ hm).trans_le (a.cut.high_bound j hj)

/-- Each row contributes at most one label to a given stock. -/
theorem stock_image_card {A B : Type*} [DecidableEq B] (S : Finset A) (proj : A → B) (h : Function.Injective proj) :
    (S.image proj).card = S.card := Finset.card_image_of_injective _ h

/-- All label maps at a fixed role slot are injective, since the same label
cannot belong to two different rows of the assignment. -/
theorem assigned_injective {I : Instance} {f : Assignment I} {R : Finset (Rows I)}
    (proj : ↥R → Label I) (placement : ∀ j, f (proj j) = j.val) : Function.Injective proj := by
  intro u v he
  exact Subtype.ext ((placement u).symm.trans ((congrArg f he).trans (placement v)))

theorem assigned_images_disjoint {I : Instance} {f : Assignment I} {R T : Finset (Rows I)}
    (S : Finset ↥R) (U : Finset ↥T) (p : ↥R → Label I) (q : ↥T → Label I)
    (hp : ∀ j, f (p j) = j.val) (hq : ∀ j, f (q j) = j.val)
    (hd : ∀ a ∈ S, ∀ b ∈ U, a.val = b.val → p a ≠ q b) : Disjoint (S.image p) (U.image q) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hj
  have h : a.val = b.val := (hp a).symm.trans ((congrArg f he.symm).trans (hq b))
  exact hd a ha b hb h he.symm

end

end BFAbsolute.Tail
