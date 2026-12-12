import BFAbsolute.Prefix.AugmentedOrder
import Mathlib.Algebra.Order.BigOperators.Group.List

namespace BFAbsolute.Prefix

open BFShared
open scoped BigOperators

/-- The virtual coordinates have zero raw increment; all adjustments are debits. -/
noncomputable def liftIncrement {n v : ℕ} (x : Fin n → ℝ) (debit : Fin (n + v) → ℝ)
    (i : Fin (n + v)) : ℝ := ((realLabel i).map x).getD 0 - debit i

@[simp] theorem liftIncrement_realIn {n v : ℕ} (x : Fin n → ℝ) (debit : Fin (n + v) → ℝ) (i : Fin n) :
    liftIncrement x debit (realIn v i) = x i - debit (realIn v i) := by simp [liftIncrement]

private theorem take_filterMap_lift {α β : Type*} (f : α → Option β) (l : List α) (t : ℕ)
    (ht : t ≤ (l.filterMap f).length) : ∃ u ≤ l.length, (l.take u).filterMap f = (l.filterMap f).take t := by
  induction l generalizing t with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    cases t with
    | zero => exact ⟨0, Nat.zero_le _, by simp⟩
    | succ t =>
      cases h : f a with
      | none =>
        rw [List.filterMap_cons_none h] at ht
        obtain ⟨u, hu, he⟩ := ih (t + 1) ht
        exact ⟨u + 1, Nat.succ_le_succ hu, by simp [h, he]⟩
      | some b =>
        rw [List.filterMap_cons_some h] at ht
        obtain ⟨u, hu, he⟩ := ih t (by simpa using ht)
        exact ⟨u + 1, Nat.succ_le_succ hu, by simp [h, he]⟩

private theorem sum_map_filterMap {α β : Type*} (f : α → Option β) (x : β → ℝ) (l : List α) :
    ((l.filterMap f).map x).sum = (l.map (fun a => ((f a).map x).getD 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

private theorem sum_map_sub {α : Type*} (f g : α → ℝ) (l : List α) :
    (l.map (fun i => f i - g i)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem height_eq_take_sum {m n : ℕ} (x : Fin n → ℝ) (hm : m ≤ n) :
    height (wordStep x) m = ((List.ofFn x).take m).sum := by
  rw [height_wordStep_eq_sum_cast x hm]
  rw [← List.sum_ofFn (f := fun j : Fin m => x (j.castLE hm))]
  congr 1
  apply List.ext_getElem (by simp [Nat.min_eq_left hm])
  intro i hi hi'
  simp [List.getElem_ofFn]

/-- ABS-AUG-PATH: every real prefix lifts to an augmented prefix, and its sum
loses at most the total nonnegative debit. This is pointwise, even at an
order-dependent maximizing prefix, and does not use any BF run on virtual labels. -/
theorem projected_peak_covered {n v : ℕ} (x : Fin n → ℝ) (d : Fin (n + v) → ℝ)
    (hd : ∀ i, 0 ≤ d i) (b : ℝ) (hb : ∑ i, d i ≤ b) (σ : Equiv.Perm (Fin (n + v))) :
    max (peak (wordStep (fun j => x (realOrder σ j))) n - b) 0 ≤
      peak (wordStep (fun j => liftIncrement x d (σ j))) (n + v) := by
  let r := fun j => x (realOrder σ j)
  let y := fun j => liftIncrement x d (σ j)
  change max (peak (wordStep r) n - b) 0 ≤ peak (wordStep y) (n + v)
  apply max_le
  · apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le
    intro t ht
    have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    let L := List.ofFn (fun j => σ j)
    have hlen : t ≤ (L.filterMap (realLabel (n := n))).length := by
      change t ≤ (realWord σ).length
      simpa using ht'
    obtain ⟨u, hu, he⟩ := take_filterMap_lift realLabel L t hlen
    have hu' : u ≤ n + v := by simpa [L] using hu
    have hreal : height (wordStep r) t = ((L.take u).map (fun a => ((realLabel a).map x).getD 0)).sum := by
      rw [height_eq_take_sum r ht']
      have hw : List.ofFn r = (realWord σ).map x := by
        rw [← ofFn_realOrder σ, List.map_ofFn]
        rfl
      rw [hw, ← List.map_take]
      change (((L.filterMap realLabel).take t).map x).sum = _
      rw [← he, sum_map_filterMap]
    have haug : height (wordStep y) u = ((L.take u).map (liftIncrement x d)).sum := by
      rw [height_eq_take_sum y hu', List.map_take, List.map_ofFn]
      rfl
    have hdebit : ((L.take u).map d).sum ≤ b := by
      have hsub : List.Sublist ((L.take u).map d) (L.map d) := (List.take_sublist u L).map d
      have hL : (L.map d).sum = ∑ i, d i := by
        dsimp only [L]
        rw [List.map_ofFn, List.sum_ofFn]
        exact Equiv.sum_comp σ d
      refine (hsub.sum_le_sum ?_).trans (hL.symm ▸ hb)
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact hd i
    have hp := height_le_peak (wordStep y) hu'
    rw [haug] at hp
    change ((L.take u).map (fun i => ((realLabel i).map x).getD 0 - d i)).sum ≤ _ at hp
    rw [sum_map_sub] at hp
    linarith only [hp, hdebit, hreal]
  · have h := height_le_peak (wordStep y) (Nat.zero_le (n + v))
    simpa [height] using h

/-- The input's clipped error is covered on each augmented permutation; the
only BF term on the left is on the original instance `I`. -/
theorem clipped_le_augmented_peak (I : Instance) (p : ℝ) (v : ℕ) (d : Fin (I.n + v) → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hb : ∑ i, d i ≤ deficit I - p * (opt I : ℝ))
    (σ : Equiv.Perm (Fin (I.n + v))) :
    clipped I p (realOrder σ) ≤ peak (wordStep (fun j =>
      liftIncrement (fun i => (4 / 3 : ℝ) * I.size i - Cut.price (1 / 4) (I.size i)) d (σ j))) (I.n + v) := by
  have h := projected_peak_covered (fun i => (4 / 3 : ℝ) * I.size i - Cut.price (1 / 4) (I.size i))
    d hd _ hb σ
  rw [peak_eq_cut_maxPrefix I (realOrder σ) (1 / 4) (4 / 3)] at h
  exact h

theorem clipped_mean_le_augmented_peak (I : Instance) (p : ℝ) (v : ℕ) (d : Fin (I.n + v) → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hb : ∑ i, d i ≤ deficit I - p * (opt I : ℝ)) :
    permMean I (clipped I p) ≤ 𝔼 σ : Equiv.Perm (Fin (I.n + v)), peak (wordStep (fun j =>
      liftIncrement (fun i => (4 / 3 : ℝ) * I.size i - Cut.price (1 / 4) (I.size i)) d (σ j))) (I.n + v) := by
  rw [permMean_eq_expect, ← realOrder_uniform I.n v (clipped I p)]
  exact Finset.expect_le_expect fun σ _ => clipped_le_augmented_peak I p v d hd hb σ

end BFAbsolute.Prefix
