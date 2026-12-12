import BFAbsolute.Head.FullCut
import BFAbsolute.Tail.UniformProjection
import Mathlib.Data.List.Sort
import Mathlib.Data.List.NodupEquivFin

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut
open scoped BigOperators

abbrev ThirdLarge (I : Instance) := {i : Label I // 1 / 2 < I.size i}
abbrev ThirdMedium (I : Instance) := {i : Label I // 1 / 3 < I.size i ∧ I.size i ≤ 1 / 2}
abbrev ThirdCore (I : Instance) := {i : Label I // 1 / 3 < I.size i}

/-- Complete core inventory, with the medium indexed by its own optimal-row
large. No relabeling of equal-size physical items is performed. -/
structure FullThirdMatching (I : Instance) where
  large : Fin (opt I) ≃ ThirdLarge I
  medium : Fin (opt I) ≃ ThirdMedium I
  antitone_large : Antitone (fun j => I.size (large j).val)
  fit : ∀ i j, i ≤ j → I.size (medium i).val + I.size (large j).val ≤ 1

noncomputable section

theorem exists_full_third_matching (I : Instance)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ)) : Nonempty (FullThirdMatching I) := by
  classical
  obtain ⟨pack, hp⟩ := (opt_spec I).2.1
  let S (j : Fin (opt I)) := Finset.univ.filter fun i : Label I => pack i = j
  have hs (j : Fin (opt I)) : ∃ l ∈ S j, ∃ m ∈ S j, l ≠ m ∧
      1 / 2 < I.size l ∧ I.size l < 2 / 3 ∧ 1 / 3 < I.size m ∧ I.size m ≤ 1 / 2 ∧
        (∑ i ∈ ((S j).erase l).erase m, I.size i) < 1 / 6 :=
    full_third_row (S j) I.size (fun i _ => I.size_pos i) (hp j) (full_third_opt_units I pack hp hfull j)
  choose l hls m hms hsep hL hLu hM hMu hDust using hs
  have hlrow (j : Fin (opt I)) : pack (l j) = j := (Finset.mem_filter.mp (hls j)).2
  have hmrow (j : Fin (opt I)) : pack (m j) = j := (Finset.mem_filter.mp (hms j)).2
  have hrest (i : Label I) (hLne : i ≠ l (pack i)) (hMne : i ≠ m (pack i)) : I.size i < 1 / 6 := by
    have hi : i ∈ ((S (pack i)).erase (l (pack i))).erase (m (pack i)) :=
      Finset.mem_erase.mpr ⟨hMne, Finset.mem_erase.mpr ⟨hLne, by simp [S]⟩⟩
    exact (Finset.single_le_sum (fun j _ => (I.size_pos j).le) hi).trans_lt (hDust (pack i))
  have hlbij : Function.Bijective (fun j : Fin (opt I) => (⟨l j, hL j⟩ : ThirdLarge I)) := by
    constructor
    · intro a b h
      have he : l a = l b := congrArg Subtype.val h
      exact (hlrow a).symm.trans ((congrArg pack he).trans (hlrow b))
    · intro i
      refine ⟨pack i.val, Subtype.ext ?_⟩
      by_contra hne
      have hne' : i.val ≠ m (pack i.val) := by
        intro h; have := i.property; rw [h] at this; linarith only [this, hMu (pack i.val)]
      have h := hrest i.val (Ne.symm hne) hne'
      linarith only [i.property, h]
  have hmbij : Function.Bijective (fun j : Fin (opt I) => (⟨m j, hM j, hMu j⟩ : ThirdMedium I)) := by
    constructor
    · intro a b h
      have he : m a = m b := congrArg Subtype.val h
      exact (hmrow a).symm.trans ((congrArg pack he).trans (hmrow b))
    · intro i
      refine ⟨pack i.val, Subtype.ext ?_⟩
      by_contra hne
      have hne' : i.val ≠ l (pack i.val) := by
        intro h; have hh := i.property.2; rw [h] at hh; linarith only [hh, hL (pack i.val)]
      have := hrest i.val hne' (Ne.symm hne)
      linarith only [this, i.property.1]
  let a := Equiv.ofBijective _ hlbij
  let b := Equiv.ofBijective _ hmbij
  let rel (i j : Fin (opt I)) : Bool := decide (I.size (l j) ≤ I.size (l i))
  let ranks := (List.finRange (opt I)).mergeSort rel
  have hperm : ranks.Perm (List.finRange (opt I)) := List.mergeSort_perm _ _
  have hrlen : ranks.length = opt I := hperm.length_eq.trans List.length_finRange
  let ev := List.Nodup.getEquivOfForallMemList ranks (hperm.nodup_iff.mpr (List.nodup_finRange _))
    (fun i => hperm.mem_iff.mpr (List.mem_finRange i))
  let σ : Equiv.Perm (Fin (opt I)) := (finCongr hrlen.symm).trans ev
  have hsorted : List.Pairwise (fun i j => I.size (l j) ≤ I.size (l i)) ranks := by
    have htrans (i j k : Fin (opt I)) (h₁ : rel i j) (h₂ : rel j k) : rel i k := by
      exact decide_eq_true ((of_decide_eq_true h₂).trans (of_decide_eq_true h₁))
    have htotal (i j : Fin (opt I)) : (rel i j || rel j i) = true := by
      simp only [rel, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    simpa [ranks, rel] using List.sorted_mergeSort htrans htotal (List.finRange (opt I))
  have hsort : Antitone (fun j => I.size (l (σ j))) := by
    intro i j h
    haveI : IsRefl (Fin (opt I)) (fun a b => I.size (l b) ≤ I.size (l a)) := ⟨fun _ => le_rfl⟩
    have hcast : i.cast hrlen.symm ≤ j.cast hrlen.symm := h
    exact List.Sorted.rel_get_of_le hsorted hcast
  have hdiag (j : Fin (opt I)) : I.size (m j) + I.size (l j) ≤ 1 := by
    have hh : ({m j, l j} : Finset (Label I)) ⊆ S j :=
      Finset.insert_subset_iff.mpr ⟨hms j, Finset.singleton_subset_iff.mpr (hls j)⟩
    have hh' := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hh
      (fun i _ _ => (I.size_pos i).le)
    rw [Finset.sum_insert (by simpa using (hsep j).symm), Finset.sum_singleton] at hh'
    exact hh'.trans (hp j)
  refine ⟨⟨σ.trans a, σ.trans b, hsort, ?_⟩⟩
  intro i j h
  change I.size (m (σ i)) + I.size (l (σ j)) ≤ 1
  exact (add_le_add_left (hsort h) _).trans (hdiag (σ i))

variable {I : Instance} (A : FullThirdMatching I)

/-- Core labels split bijectively by medium/large and their matched rank. -/
def FullThirdMatching.coreEquiv : Fin (opt I) ⊕ Fin (opt I) ≃ ThirdCore I :=
  (Equiv.sumCongr A.medium A.large).trans
    { toFun := Sum.elim (fun i => ⟨i.val, i.property.1⟩) (fun i => ⟨i.val, by linarith only [i.property]⟩)
      invFun := fun i => if h : I.size i.val ≤ 1 / 2 then Sum.inl ⟨i.val, i.property, h⟩
        else Sum.inr ⟨i.val, lt_of_not_ge h⟩
      left_inv := by
        rintro (i | i)
        · simp only [Sum.elim_inl, dif_pos i.property.2]
        · simp only [Sum.elim_inr, dif_neg (not_le.mpr i.property)]
      right_inv := by
        intro i
        dsimp only
        split <;> rfl }

/-- Numeric code: first all matched media, then the nonincreasing larges.
The decoder is extended arbitrarily off the physical core set. -/
def FullThirdMatching.code (i : Label I) : ℕ :=
  if hi : 1 / 3 < I.size i then
    match A.coreEquiv.symm ⟨i, hi⟩ with
    | Sum.inl a => a.val
    | Sum.inr a => opt I + a.val
  else 0

theorem FullThirdMatching.code_range (i : ThirdCore I) : A.code i.val < 2 * opt I := by
  rw [code, dif_pos i.property]
  cases h : A.coreEquiv.symm i with
  | inl a => change a.val < 2 * opt I; have := a.isLt; omega
  | inr a => change opt I + a.val < 2 * opt I; have := a.isLt; omega

theorem FullThirdMatching.code_medium (i : Label I) (hi : 1 / 3 < I.size i) :
    A.code i < opt I ↔ I.size i ≤ 1 / 2 := by
  rw [code, dif_pos hi]
  have he := A.coreEquiv.apply_symm_apply ⟨i, hi⟩
  cases h : A.coreEquiv.symm ⟨i, hi⟩ with
  | inl a =>
    rw [h] at he
    have hv : (A.medium a).val = i := congrArg Subtype.val he
    have hm : I.size i ≤ 1 / 2 := hv ▸ (A.medium a).property.2
    exact ⟨fun _ => hm, fun _ => a.isLt⟩
  | inr a =>
    rw [h] at he
    have hv : (A.large a).val = i := congrArg Subtype.val he
    have hl : 1 / 2 < I.size i := hv ▸ (A.large a).property
    constructor
    · intro h; change opt I + a.val < opt I at h; omega
    · exact fun h => (not_le_of_gt hl h).elim

theorem FullThirdMatching.code_fit (m l : Label I) (hm : 1 / 3 < I.size m) (hm' : I.size m ≤ 1 / 2)
    (hl : 1 / 2 < I.size l) (hle : A.code m ≤ A.code l - opt I) : I.size m + I.size l ≤ 1 := by
  have hl' : 1 / 3 < I.size l := by linarith only [hl]
  let i := A.medium.symm ⟨m, hm, hm'⟩
  let j := A.large.symm ⟨l, hl⟩
  have hm₀ : A.coreEquiv (Sum.inl i) = ⟨m, hm⟩ := by
    apply Subtype.ext
    change (A.medium i).val = m
    exact congrArg Subtype.val (A.medium.apply_symm_apply ⟨m, hm, hm'⟩)
  have hl₀ : A.coreEquiv (Sum.inr j) = ⟨l, hl'⟩ := by
    apply Subtype.ext
    change (A.large j).val = l
    exact congrArg Subtype.val (A.large.apply_symm_apply ⟨l, hl⟩)
  have hm₁ : A.coreEquiv.symm ⟨m, hm⟩ = Sum.inl i := by rw [← hm₀, Equiv.symm_apply_apply]
  have hl₁ : A.coreEquiv.symm ⟨l, hl'⟩ = Sum.inr j := by rw [← hl₀, Equiv.symm_apply_apply]
  rw [code, dif_pos hm, hm₁, code, dif_pos hl', hl₁] at hle
  have hfin : i ≤ j := by change i.val ≤ j.val; dsimp at hle; omega
  have h := A.fit i j hfin
  change I.size (A.medium i).val + I.size (A.large j).val ≤ 1 at h
  rw [show A.medium i = ⟨m, hm, hm'⟩ from A.medium.apply_symm_apply _,
      show A.large j = ⟨l, hl⟩ from A.large.apply_symm_apply _] at h
  exact h

/-- The full fixed stock, not an event- or cut-dependent sample. -/
def thirdStock (I : Instance) : Finset (Label I) :=
  Finset.univ.filter (fun i => 1 / 3 < I.size i)

theorem mem_thirdStock (I : Instance) (i : Label I) : i ∈ thirdStock I ↔ 1 / 3 < I.size i := by
  simp only [thirdStock, Finset.mem_filter, Finset.mem_univ, true_and]

def FullThirdMatching.number : ↥(thirdStock I) ≃ Fin (2 * opt I) :=
  (Equiv.subtypeEquivRight (mem_thirdStock I)).trans
    (A.coreEquiv.symm.trans (finSumFinEquiv.trans (finCongr (by omega))))

theorem FullThirdMatching.number_eq_code (i : ↥(thirdStock I)) : (A.number i).val = A.code i.val := by
  have hi := (mem_thirdStock I i.val).mp i.property
  rw [code, dif_pos hi]
  unfold number
  simp only [Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  cases h : A.coreEquiv.symm ⟨i.val, hi⟩ with
  | inl a => rw [finSumFinEquiv_apply_left]; rfl
  | inr a => rw [finSumFinEquiv_apply_right]; rfl

/-- Compose the fixed-stock projection with a deterministic label ranking.
The complete projected word is precisely uniform on the numeric labels,
including orders of items whose physical sizes tie. -/
theorem FullThirdMatching.coded_expect (F : List ℕ → ℝ) :
    permMean I (fun π => F ((project I (thirdStock I) π).map A.code)) =
      𝔼 τ : Equiv.Perm (Fin (2 * opt I)), F (List.ofFn fun j => (τ j).val) := by
  let S := thirdStock I
  let e : ↥S ≃ Fin (2 * opt I) := A.number
  let hLen : (2 * opt I) = S.card := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_fin] at he
    exact he.symm
  let g : Fin (2 * opt I) ≃ ↥S := (finCongr hLen).trans S.equivFin.symm
  let W : Equiv.Perm ↥S ≃ Equiv.Perm (Fin (2 * opt I)) :=
    { toFun := fun σ => g.trans (σ.trans e)
      invFun := fun τ => g.symm.trans (τ.trans e.symm)
      left_inv := by intro σ; ext x; simp
      right_inv := by intro τ; ext x; simp }
  let Fs (σ : Equiv.Perm ↥S) := F ((Tail.projectWordOf I S σ).map A.code)
  have heq (σ : Equiv.Perm ↥S) :
      (Tail.projectWordOf I S σ).map A.code = List.ofFn (fun j => (W σ j).val) := by
    rw [Tail.projectWordOf, List.map_ofFn]
    apply List.ext_getElem
    · simp only [List.length_ofFn, hLen]
    · intro i hi hj
      simp only [List.getElem_ofFn, Function.comp_apply]
      rw [← A.number_eq_code]
      rfl
  change permMean I (fun π => F ((project I S π).map A.code)) = _
  conv_lhs => congr; ext π; rw [← Tail.projectWordOf_projectOrder I S π]
  change permMean I (fun π => Fs (Tail.projectOrder I S π)) = _
  rw [Tail.projectOrder_expect]
  apply Fintype.expect_equiv W
  intro σ
  exact congrArg F (heq σ)

end

end BFAbsolute.Head
