import BFAbsolute.Head.PivotCircle
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop

namespace BFAbsolute.Head.Pivot

open scoped BigOperators

/-- Weighted sum in word order, with the empty sum equal to zero. -/
noncomputable def stepSum {α : Type*} (x : α → ℝ) (w : List α) : ℝ := (w.map x).sum

@[simp] theorem stepSum_nil {α : Type*} (x : α → ℝ) : stepSum x [] = 0 := rfl

@[simp] theorem stepSum_cons {α : Type*} (x : α → ℝ) (a : α) (w : List α) :
    stepSum x (a :: w) = x a + stepSum x w := rfl

@[simp] theorem stepSum_append {α : Type*} (x : α → ℝ) (u w : List α) :
    stepSum x (u ++ w) = stepSum x u + stepSum x w := by simp [stepSum, List.sum_append]

/-- The actual bound on all linear prefix sums, including the empty prefix. -/
def PrefixBound {α : Type*} (x : α → ℝ) (d : ℝ) (w : List α) : Prop :=
  ∀ k ≤ w.length, stepSum x (w.take k) ≤ d

private def ScanBound {α : Type*} (x : α → ℝ) (d : ℝ) : ℝ → List α → Prop
  | z, [] => z ≤ d
  | z, a :: w => z ≤ d ∧ ScanBound x d (z + x a) w

private theorem scanBound_iff {α : Type*} (x : α → ℝ) (d z : ℝ) (w : List α) :
    ScanBound x d z w ↔ ∀ k ≤ w.length, z + stepSum x (w.take k) ≤ d := by
  induction w generalizing z with
  | nil => simp [ScanBound]
  | cons a w ih =>
    rw [ScanBound, ih]
    constructor
    · rintro ⟨hz, htail⟩ (k | k) hk
      · simpa using hz
      · simpa [add_assoc] using htail k (by simpa using hk)
    · intro h
      refine ⟨by simpa using (h 0 (by simp)), fun k hk => ?_⟩
      simpa [add_assoc] using h (k + 1) (by simpa using hk)

private theorem scanBound_append {α : Type*} (x : α → ℝ) (d z : ℝ) (u w : List α) :
    ScanBound x d z (u ++ w) ↔ ScanBound x d z u ∧ ScanBound x d (z + stepSum x u) w := by
  induction u generalizing z with
  | nil =>
    have hfirst : ScanBound x d z w → z ≤ d := by
      cases w with
      | nil => exact id
      | cons => exact And.left
    simpa [ScanBound] using (and_iff_right_of_imp hfirst).symm
  | cons a u ih => simp [ScanBound, ih, add_assoc, and_assoc]

private theorem scanBound_nonnegative {α : Type*} (x : α → ℝ) (d z : ℝ) (w : List α)
    (h : ∀ a ∈ w, 0 ≤ x a) : ScanBound x d z w ↔ z + stepSum x w ≤ d := by
  induction w generalizing z with
  | nil => simp [ScanBound]
  | cons a w ih =>
    rw [ScanBound, ih (z + x a) (fun b hb => h b (by simp [hb])), stepSum_cons, add_assoc]
    refine and_iff_right_of_imp fun hsum => ?_
    have hs : 0 ≤ stepSum x w := by
      unfold stepSum
      exact List.sum_nonneg (fun b hb => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        exact h c (by simp [hc]))
    linarith only [hsum, hs, h a (by simp)]

/-- With nonnegative steps and nonpositive total weight, all actual prefix
sums are at most zero. This is the zero-negative-label branch. -/
theorem prefixBound_of_nonnegative_of_sum_nonpos {α : Type*} (x : α → ℝ) (w : List α)
    (h : ∀ a ∈ w, 0 ≤ x a) (ht : stepSum x w ≤ 0) : PrefixBound x 0 w := by
  have hs := (scanBound_nonnegative x 0 0 w h).2 (by simpa using ht)
  simpa [PrefixBound] using (scanBound_iff x 0 0 w).1 hs

namespace GapWord

/-- Heights at the ends of the gaps, in order, relative to starting height `z`. -/
noncomputable def endHeights {α : Type*} (x : α → ℝ) (z : ℝ) : GapWord α → List ℝ
  | .last g => [z + stepSum x g]
  | .next g b r => (z + stepSum x g) :: endHeights x (z + stepSum x g + x b) r

private theorem scanBound_iff_endHeights {α : Type*} {neg : α → Bool} {x : α → ℝ}
    (hg : ∀ a, neg a = false → 0 ≤ x a)
    (e : GapWord α) (he : e.Valid neg) (d z : ℝ) :
    ScanBound x d z e.assemble ↔ ∀ y ∈ e.endHeights x z, y ≤ d := by
  induction e generalizing z with
  | last g =>
    simpa [assemble, endHeights] using scanBound_nonnegative x d z g (fun a ha => hg a (he a ha))
  | next g b r ih =>
    obtain ⟨hgn, hbn, hr⟩ := he
    rw [assemble, scanBound_append, scanBound_nonnegative x d z g (fun a ha => hg a (hgn a ha)),
      ScanBound, ih hr (z + stepSum x g + x b)]
    simp [endHeights]

/-- Exact endpoint test for the actual linear word. Intermediate prefixes
inside a gap cannot exceed its end, including the start of the next gap just
after a separator. -/
theorem prefixBound_iff_endHeights {α : Type*} {neg : α → Bool} {x : α → ℝ}
    (hg : ∀ a, neg a = false → 0 ≤ x a)
    (e : GapWord α) (he : e.Valid neg) (d : ℝ) :
    PrefixBound x d e.assemble ↔ ∀ y ∈ e.endHeights x 0, y ≤ d := by
  simpa [PrefixBound] using (scanBound_iff x d 0 e.assemble).symm.trans
    (scanBound_iff_endHeights hg e he d 0)

@[simp] theorem length_endHeights {α : Type*} (x : α → ℝ) (z : ℝ) (e : GapWord α) :
    (e.endHeights x z).length = e.gaps.length := by
  induction e generalizing z with
  | last => rfl
  | next g b r ih => simp [endHeights, gaps, ih]

/-- Endpoint height is the sum of the first `k+1` gap weights and the first
`k` separator weights, plus the starting height. -/
theorem getElem_endHeights {α : Type*} (x : α → ℝ) (z : ℝ) (e : GapWord α)
    (k : ℕ) (hk : k < (e.endHeights x z).length) :
    (e.endHeights x z)[k] = z + stepSum (stepSum x) (e.gaps.take (k + 1)) +
      stepSum x (e.negativeOrder.take k) := by
  induction e generalizing k z with
  | last g =>
    have hk₀ : k = 0 := by simpa [endHeights] using hk
    subst k
    simp [endHeights, gaps, negativeOrder]
  | next g b r ih =>
    cases k with
    | zero => simp [endHeights, gaps, negativeOrder]
    | succ k =>
      have hk' : k < (r.endHeights x (z + stepSum x g + x b)).length := by
        simpa [endHeights] using hk
      simp only [endHeights, List.getElem_cons_succ, gaps, negativeOrder, List.take_succ_cons,
        stepSum_cons]
      rw [ih _ _ hk']
      abel

end GapWord

private theorem sum_take_ofFn_slot {n : ℕ} [NeZero n] (f : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) :
    ((List.ofFn f).take k).sum = ∑ j ∈ Finset.range k, f (slot n j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := by omega
    have hlen : k < (List.ofFn f).length := by simpa using hkn
    rw [← List.take_append_getElem hlen, List.sum_append, ih (by omega), Finset.sum_range_succ]
    simp only [List.getElem_ofFn, List.sum_cons, List.sum_nil, add_zero]
    rw [show slot n k = ⟨k, hkn⟩ from slot_val ⟨k, hkn⟩]

/-- The virtually marked linear coordinates have one gain per gap and one
real drop per separator. The virtual drop is at the end and is not read. -/
theorem endHeights_eq_height {α : Type*} {m : ℕ} (e : GapWord α) (x : α → ℝ)
    (gain drop : Fin (m + 1) → ℝ) (d : ℝ)
    (hg : List.ofFn gain = e.gaps.map (stepSum x))
    (hb : List.ofFn drop = e.negativeOrder.map (fun b => -x b) ++ [d])
    (i : Fin (m + 1)) :
    (e.endHeights x 0)[i.val]'(by
      rw [GapWord.length_endHeights, ← List.length_map (f := stepSum x), ← hg, List.length_ofFn]
      exact i.isLt) = height gain drop i := by
  rw [GapWord.getElem_endHeights, zero_add]
  have hneg : e.negativeOrder.length = m := by
    have heq := congrArg List.length hb
    simpa using heq.symm
  have hs₁ := sum_take_ofFn_slot gain (i.val + 1) (by omega)
  have hs₂ := sum_take_ofFn_slot drop i.val (by omega)
  rw [hg, ← List.map_take] at hs₁
  rw [hb, List.take_append_of_le_length (by simp [hneg]; omega), ← List.map_take] at hs₂
  have hn (w : List α) : stepSum (fun b => -x b) w = -stepSum x w := by
    induction w with
    | nil => simp
    | cons b w ih => simp only [stepSum_cons, ih]; abel
  change stepSum (stepSum x) (e.gaps.take (i.val + 1)) = _ at hs₁
  change stepSum (fun b => -x b) (e.negativeOrder.take i.val) = _ at hs₂
  rw [hn] at hs₂
  rw [hs₁, Finset.sum_range_succ, height, Finset.sum_sub_distrib]
  linarith only [hs₂]

/-- The actual prefix-height event equals the finite pre-drop height bound
in normalized linear coordinates. The final block is included. -/
theorem prefixBound_iff_height {α : Type*} {neg : α → Bool} {m : ℕ}
    (e : GapWord α) (x : α → ℝ) (gain drop : Fin (m + 1) → ℝ) (d : ℝ)
    (he : e.Valid neg) (hn : ∀ a, neg a = false → 0 ≤ x a)
    (hg : List.ofFn gain = e.gaps.map (stepSum x))
    (hb : List.ofFn drop = e.negativeOrder.map (fun b => -x b) ++ [d]) :
    PrefixBound x d e.assemble ↔ ∀ j : Fin (m + 1), height gain drop j ≤ d := by
  rw [GapWord.prefixBound_iff_endHeights hn e he]
  have hl : (e.endHeights x 0).length = m + 1 := by
    have h := congrArg List.length hg
    simpa using h.symm
  constructor
  · intro h j
    rw [← endHeights_eq_height e x gain drop d hg hb j]
    exact h _ (List.getElem_mem (hl.symm ▸ j.isLt))
  · intro h y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [endHeights_eq_height e x gain drop d hg hb ⟨j, hl ▸ hj⟩]
    exact h ⟨j, hl ▸ hj⟩

/-- The finite slot at offset `k` from the start of the normalized word is
at offset `k+1` after the original virtual slot. -/
theorem cutRotate_slot {m : ℕ} (i : Fin (m + 1)) (k : ℕ) :
    cutRotate (Fin.last m) i (slot (m + 1) k) = slot (m + 1) (i.val + k + 1) := by
  rw [cutRotate_from_last]
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_one', slot, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- The normalized segment height is exactly the original relative cut height.
The first normalized block is offset one; the last is the old marked block. -/
theorem height_rotate_eq_cutHeight {m : ℕ} (gain drop : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (k : ℕ) :
    height (gain ∘ cutRotate (Fin.last m) i) (drop ∘ cutRotate (Fin.last m) i) k =
      cutHeight gain drop i (k + 1) := by
  induction k with
  | zero =>
    rw [height, cutHeight, height_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Function.comp_apply,
      cutRotate_slot, slot_val, Nat.add_zero]
    abel
  | succ k ih =>
    rw [height_succ, ih]
    simp only [Function.comp_apply, cutRotate_slot, cutHeight]
    rw [show i.val + (k + 1 + 1) = i.val + (k + 1) + 1 by omega, height_succ]
    simp only [Nat.add_assoc]
    abel

/-- A cut is good exactly when the linear word produced by that cut has
all actual prefixes below the threshold. The virtual drop is omitted. -/
theorem prefixBound_iff_cutGood {α : Type*} {neg : α → Bool} {m : ℕ}
    (e : GapWord α) (x : α → ℝ) (gain drop : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (d : ℝ)
    (he : e.Valid neg) (hn : ∀ a, neg a = false → 0 ≤ x a) (hd : 0 ≤ d)
    (hg : List.ofFn (gain ∘ cutRotate (Fin.last m) i) = e.gaps.map (stepSum x))
    (hb : List.ofFn (drop ∘ cutRotate (Fin.last m) i) = e.negativeOrder.map (fun b => -x b) ++ [d]) :
    PrefixBound x d e.assemble ↔ CutGood gain drop i d := by
  rw [prefixBound_iff_height e x _ _ d he hn hg hb]
  constructor
  · intro h
    refine ⟨hd, fun k hk hkn => ?_⟩
    have hh := h ⟨k - 1, by omega⟩
    rw [height_rotate_eq_cutHeight] at hh
    simpa only [show k - 1 + 1 = k by omega] using hh
  · intro h j
    rw [height_rotate_eq_cutHeight]
    exact h.2 (j.val + 1) (by omega) j.isLt

end BFAbsolute.Head.Pivot
