import BFAbsolute.Head.PeakConvex
import BFAbsolute.Prefix.AugmentedPeak
import Mathlib.Data.Fintype.Sum

/-! Generic zero-extension lemma from Head/MajorizationPadding, reproduced
locally because the locked cached object for that file is absent. -/
namespace BFAbsolute.Rank78

open BFAbsolute.Head BFAbsolute.Prefix
open scoped BigOperators

private theorem height_eq_list_take_sum {m n : ℕ} (x : Fin n → ℝ) (hm : m ≤ n) :
    height (wordStep x) m = ((List.ofFn x).take m).sum := by
  rw [height_wordStep_eq_sum_cast x hm, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem (by simp [Nat.min_eq_left hm])
  intro i hi hj
  simp

private theorem sum_map_filterMap_real {α β : Type*} (f : α → Option β) (x : β → ℝ) (l : List α) :
    ((l.filterMap f).map x).sum = (l.map (fun a => ((f a).map x).getD 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

private theorem addCases_zero_eq_lift {n v : ℕ} (x : Fin n → ℝ) :
    (Fin.addCases x (fun _ : Fin v => 0)) = liftIncrement x 0 := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.addCases_left]
    change x i = liftIncrement x 0 (realIn v i)
    simp
  | right i =>
    rw [Fin.addCases_right]
    simp [liftIncrement, realLabel, show ¬ n + (i : ℕ) < n by omega]

/-- Zero padding preserves the actual maximum prefix sum on each augmented
order when projected to the corresponding order of the retained labels. -/
theorem permPeak_zero_pad {n v : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin (n + v))) :
    permPeak (Fin.addCases x (fun _ : Fin v => 0)) σ = permPeak x (realOrder σ) := by
  rw [addCases_zero_eq_lift]
  apply le_antisymm
  · let L := List.ofFn (fun j => σ j)
    let f : Fin (n + v) → ℝ := fun i => ((realLabel i).map x).getD 0
    refine (Finset.sup'_le_iff ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _).2 ?_
    intro t ht
    have ht' : t ≤ n + v := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    let m := ((L.take t).filterMap realLabel).length
    have hsplit : realWord σ = (L.take t).filterMap realLabel ++ (L.drop t).filterMap realLabel := by
      rw [← List.filterMap_append, List.take_append_drop]
      rfl
    have hm' : m ≤ (realWord σ).length := by
      rw [hsplit, List.length_append]
      exact Nat.le_add_right _ _
    have hm : m ≤ n := hm'.trans_eq (realWord_length σ)
    have htake : (realWord σ).take m = (L.take t).filterMap realLabel := by
      rw [hsplit]
      simp [m]
    let r := fun j => x (realOrder σ j)
    have hw : List.ofFn r = (realWord σ).map x := by
      rw [← ofFn_realOrder σ, List.map_ofFn]
      rfl
    have hreal : height (wordStep r) m = ((L.take t).map f).sum := by
      rw [height_eq_list_take_sum r hm, hw, ← List.map_take, htake, sum_map_filterMap_real]
    have haug : height (wordStep (fun j => liftIncrement x 0 (σ j))) t = ((L.take t).map f).sum := by
      rw [height_eq_list_take_sum _ ht', List.map_take, List.map_ofFn]
      simp [f, liftIncrement, Function.comp_def]
    exact haug.trans_le (hreal.symm.trans_le (height_le_peak (wordStep r) hm))
  · have h := projected_peak_covered x (0 : Fin (n + v) → ℝ)
      (fun _ => le_rfl) 0 (by simp) σ
    exact (le_max_left _ _).trans (by simpa [permPeak] using h)

/-- Deleting any number of appended zero labels preserves the uniform mean
of every scalar observable of the maximum prefix sum. -/
theorem peakFunctional_zero_pad {n v : ℕ} (φ : ℝ → ℝ) (x : Fin n → ℝ) :
    peakFunctional φ (Fin.addCases x (fun _ : Fin v => 0)) = peakFunctional φ x := by
  unfold peakFunctional
  simp_rw [permPeak_zero_pad]
  exact realOrder_uniform n v (fun π => φ (permPeak x π))

/-- The retained labels can be anywhere, not necessarily the first `n` labels. -/
theorem peakFunctional_eq_of_zero_extension {n v : ℕ} (φ : ℝ → ℝ)
    (e : Fin n ↪ Fin (n + v)) {x : Fin n → ℝ} {y : Fin (n + v) → ℝ}
    (hkeep : ∀ i, y (e i) = x i) (hzero : ∀ j ∉ Set.range e, y j = 0) :
    peakFunctional φ y = peakFunctional φ x := by
  let s : Set (Fin (n + v)) := Set.range (realIn v)
  let f (i : Fin (n + v)) := ((realLabel i).map e).getD i
  have hf (i : Fin n) : f (realIn v i) = e i := by simp [f]
  have hm : s.MapsTo f (Finset.univ : Finset (Fin (n + v))) := fun _ _ => Finset.mem_univ _
  have hinj : s.InjOn f := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hf, hf] at h
    rw [e.injective h]
  obtain ⟨g, hg⟩ := hm.exists_equiv_extend_of_card_eq Finset.card_univ.symm hinj
  let τ : Equiv.Perm (Fin (n + v)) := g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hτ (i : Fin n) : τ (realIn v i) = e i :=
    (hg (realIn v i) ⟨i, rfl⟩).trans (hf i)
  have hrow : y ∘ τ = Fin.addCases x (fun _ : Fin v => 0) := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      change y (τ (realIn v i)) = x i
      rw [hτ, hkeep]
    | right i =>
      rw [Fin.addCases_right]
      apply hzero
      rintro ⟨j, hj⟩
      have h := τ.injective ((hτ j).trans hj)
      have hv := congrArg Fin.val h
      simp [realIn] at hv
      omega
  rw [← peakFunctional_permute φ y τ, hrow, peakFunctional_zero_pad]

end BFAbsolute.Rank78
