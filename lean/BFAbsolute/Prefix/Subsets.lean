import BFAbsolute.Prefix.WithoutReplacement
import Mathlib.Data.Finset.Powerset

namespace BFAbsolute.Prefix

open BFShared
open scoped BigOperators

/-- Space of `m`-element subsets of the `n` distinct labels. -/
def labelSubsets (n m : ℕ) : Finset (Finset (Fin n)) := Finset.univ.powersetCard m

@[simp] theorem mem_labelSubsets {n m : ℕ} {s : Finset (Fin n)} :
    s ∈ labelSubsets n m ↔ s.card = m := by simp [labelSubsets]

@[simp] theorem card_labelSubsets (n m : ℕ) : (labelSubsets n m).card = n.choose m := by
  simp [labelSubsets, Finset.card_powersetCard]

/-- Relabel the entire subset by a permutation of the population. -/
def relabelSubset {n m : ℕ} (π : Equiv.Perm (Fin n)) (s : ↥(labelSubsets n m)) : ↥(labelSubsets n m) :=
  ⟨s.val.image π, mem_labelSubsets.mpr ((Finset.card_image_of_injective _ π.injective).trans (mem_labelSubsets.mp s.property))⟩

theorem relabelSubset_trans {n m : ℕ} (e π : Equiv.Perm (Fin n)) (s : ↥(labelSubsets n m)) :
    relabelSubset (e.trans π) s = relabelSubset π (relabelSubset e s) := by
  apply Subtype.ext
  simp only [relabelSubset, Finset.image_image, Equiv.coe_trans]

private def subsetPerm {n m : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (↥(labelSubsets n m)) where
  toFun := relabelSubset π
  invFun := relabelSubset π.symm
  left_inv s := by apply Subtype.ext; simp [relabelSubset, Finset.image_image, Function.comp_def]
  right_inv s := by apply Subtype.ext; simp [relabelSubset, Finset.image_image, Function.comp_def]

private theorem relabelSubset_transitive {n m : ℕ} (a b : ↥(labelSubsets n m)) :
    ∃ e : Equiv.Perm (Fin n), relabelSubset e a = b := by
  classical
  let s := a.val
  let t := b.val
  have heq : Fintype.card (↥s) = Fintype.card (↥t) := by
    rw [Fintype.card_coe, Fintype.card_coe, mem_labelSubsets.mp a.property, mem_labelSubsets.mp b.property]
  let f := Fintype.equivOfCardEq heq
  let g (i : Fin n) : Fin n := if hi : i ∈ s then (f ⟨i, hi⟩).val else i
  have hinj : Set.InjOn g (s : Set (Fin n)) := by
    intro i hi j hj h
    change i ∈ s at hi
    change j ∈ s at hj
    simp only [g, dif_pos hi, dif_pos hj] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n)
    (t := (Finset.univ : Finset (Fin n))) (by simp) (s := s) (f := g) (Finset.subset_univ _) hinj
  let e' := e.trans (Equiv.subtypeUnivEquiv fun j => Finset.mem_univ j)
  refine ⟨e', Subtype.ext ?_⟩
  change s.image e' = t
  ext j
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    change (e i).val ∈ t
    rw [he i hi]
    simpa only [g, dif_pos hi] using (f ⟨i, hi⟩).property
  · intro hj
    let u := f.symm ⟨j, hj⟩
    refine ⟨u.val, u.property, ?_⟩
    change (e u.val).val = j
    rw [he u.val u.property]
    simpa only [g, dif_pos u.property, u] using congrArg Subtype.val (f.apply_symm_apply ⟨j, hj⟩)

/-- Uniform relabeling of any fixed subset gives the uniform fixed-cardinality law. -/
theorem expect_relabelSubset {n m : ℕ} (s : ↥(labelSubsets n m)) (F : ↥(labelSubsets n m) → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), F (relabelSubset π s)) = 𝔼 a : ↥(labelSubsets n m), F a := by
  letI : Nonempty (↥(labelSubsets n m)) := ⟨s⟩
  have he (a : ↥(labelSubsets n m)) : (𝔼 π : Equiv.Perm (Fin n), F (relabelSubset π a)) =
      𝔼 π : Equiv.Perm (Fin n), F (relabelSubset π s) := by
    obtain ⟨e, h⟩ := relabelSubset_transitive s a
    apply Fintype.expect_equiv (Equiv.mulRight e)
    intro π
    change F (relabelSubset π a) = F (relabelSubset (e.trans π) s)
    rw [relabelSubset_trans, h]
  have hf (π : Equiv.Perm (Fin n)) : (𝔼 a : ↥(labelSubsets n m), F (relabelSubset π a)) =
      𝔼 a : ↥(labelSubsets n m), F a := Fintype.expect_equiv (subsetPerm π) _ _ (fun _ => rfl)
  have h1 (c : ℝ) : (𝔼 _π : Equiv.Perm (Fin n), c) = c := Fintype.expect_const _
  have h2 (c : ℝ) : (𝔼 _a : ↥(labelSubsets n m), c) = c := Fintype.expect_const _
  calc
    _ = (𝔼 _a : ↥(labelSubsets n m), (𝔼 π : Equiv.Perm (Fin n), F (relabelSubset π s))) := (h2 _).symm
    _ = (𝔼 a : ↥(labelSubsets n m), 𝔼 π : Equiv.Perm (Fin n), F (relabelSubset π a)) :=
      Finset.expect_congr rfl fun a _ => (he a).symm
    _ = (𝔼 π : Equiv.Perm (Fin n), 𝔼 a : ↥(labelSubsets n m), F (relabelSubset π a)) := Finset.expect_comm _ _ _
    _ = _ := (Finset.expect_congr rfl fun π _ => hf π).trans (h1 _)

private def firstSubset {n m : ℕ} (h : m ≤ n) : ↥(labelSubsets n m) :=
  ⟨Finset.univ.image (fun j : Fin m => j.castLE h), mem_labelSubsets.mpr (by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective h)]
    simp)⟩

theorem prefix_positive_eq_uniform_subsets {n m : ℕ} (x : Fin n → ℝ) (h : m ≤ n) :
    (𝔼 π : Equiv.Perm (Fin n), prefixPositive x h π) =
      𝔼 a : ↥(labelSubsets n m), max (∑ i ∈ a.val, x i) 0 := by
  rw [← expect_relabelSubset (firstSubset h)]
  apply Finset.expect_congr rfl
  intro π _
  simp only [prefixPositive, relabelSubset, firstSubset, Finset.image_image]
  rw [Finset.sum_image (π.injective.comp (Fin.castLE_injective h)).injOn]
  simp only [Function.comp_apply]

/-- ABS-HD in the uniform subset form of the first-moment identity. -/
theorem hunt_dyson_subsets (I : Instance) (x : Label I → ℝ) :
    permMean I (fun π => peak (wordStep (fun j => x (π j))) I.n) = ∑ t ∈ Finset.range I.n,
      (𝔼 a : ↥(labelSubsets I.n (t + 1)), max (∑ i ∈ a.val, x i) 0) / ((t : ℝ) + 1) := by
  rw [permMean_eq_expect, hunt_dyson]
  apply Finset.sum_congr rfl
  intro t ht
  have hm : t + 1 ≤ I.n := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
  simp only [height_wordStep_eq_sum_cast _ hm, ← prefix_positive_eq_uniform_subsets x hm, prefixPositive]

end BFAbsolute.Prefix
