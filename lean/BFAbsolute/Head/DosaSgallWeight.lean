import BFAbsolute.Head.DosaSgall
import BFShared.Opt
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The optimal-bin charging bound, Dósa–Sgall Lemma 4.7 and its sum.
The hypotheses identify `d₀` and `f₁` from the selected optimal packing; no
normalization or conclusion about a Best Fit weight deficit is assumed. -/

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- The distinguished small singleton or a huge item other than `f₁`. -/
def IsHItem {α : Type*} (size : α → ℝ) (d₀ f₁ : Option α) (a : α) : Prop :=
  d₀ = some a ∨ (1 / 2 < size a ∧ f₁ ≠ some a)

noncomputable def itemWeight {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (a : α) : ℝ :=
  (6 / 5) * size a + modifiedBonus size d₀ f₁ a

private theorem low_bonus_le_tenth {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (a : α) (h : ¬ IsHItem size d₀ f₁ a) :
    modifiedBonus size d₀ f₁ a ≤ 1 / 10 := by
  have hd : d₀ ≠ some a := fun h' => h (Or.inl h')
  unfold modifiedBonus
  rw [if_neg hd]
  split_ifs with hf hh
  · exact le_rfl
  · exact (h (Or.inr ⟨hh, hf⟩)).elim
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem low_bonus_le_affine {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (a : α) (h : ¬ IsHItem size d₀ f₁ a)
    (hf₁ : f₁ = some a → 1 / 2 < size a) (hpos : 0 < modifiedBonus size d₀ f₁ a) :
    modifiedBonus size d₀ f₁ a ≤ (3 / 5) * (size a - 1 / 6) := by
  have hd : d₀ ≠ some a := fun h' => h (Or.inl h')
  unfold modifiedBonus at hpos ⊢
  rw [if_neg hd] at hpos ⊢
  split_ifs at hpos ⊢ with hf hh
  · have := hf₁ hf
    linarith
  · exact (h (Or.inr ⟨hh, hf⟩)).elim
  · have hp : 0 < min (1 / 10 : ℝ) ((3 / 5) * (size a - 1 / 6)) := by
      simpa [bonusFloor, lt_max_iff] using hpos
    rw [bonusFloor, max_eq_right hp.le]
    exact min_le_right _ _

/-- Low-bonus counting: either at most `m` labels pay a bonus, or the
capacity bound improves by a sixth for each of at least `m+1` payers. -/
private theorem low_bonus_sum_le {α : Type*} [DecidableEq α] (size bonus : α → ℝ)
    (A : Finset α) (m : ℕ) (hn : ∀ a ∈ A, 0 ≤ size a ∧ 0 ≤ bonus a)
    (hsmall : ∀ a ∈ A, bonus a ≤ 1 / 10)
    (haff : ∀ a ∈ A, 0 < bonus a → bonus a ≤ (3 / 5) * (size a - 1 / 6)) :
    (∑ a ∈ A, bonus a) ≤ (m : ℝ) / 10 ∨
    (∑ a ∈ A, bonus a) ≤ (3 / 5) * ((∑ a ∈ A, size a) - (m + 1 : ℕ) / (6 : ℝ)) := by
  classical
  let P := A.filter (fun a => bonus a ≠ 0)
  have hb : ∑ a ∈ P, bonus a = ∑ a ∈ A, bonus a := Finset.sum_filter_ne_zero _
  have hP : P ⊆ A := Finset.filter_subset _ _
  by_cases hm : P.card ≤ m
  · left
    rw [← hb]
    have hm' : (P.card : ℝ) ≤ m := by exact_mod_cast hm
    calc
      _ ≤ ∑ _a ∈ P, (1 / 10 : ℝ) := Finset.sum_le_sum fun a ha => hsmall a (hP ha)
      _ ≤ (m : ℝ) / 10 := by simp [div_eq_mul_inv]; linarith
  · right
    rw [← hb]
    have hm' : (↑(m + 1) : ℝ) ≤ P.card := by exact_mod_cast (show m + 1 ≤ P.card by omega)
    have hsize : (∑ a ∈ P, size a) ≤ ∑ a ∈ A, size a :=
      Finset.sum_le_sum_of_subset_of_nonneg hP fun a ha _ => (hn a ha).1
    calc
      _ ≤ ∑ a ∈ P, (3 / 5) * (size a - 1 / 6) := by
        apply Finset.sum_le_sum
        intro a ha
        exact haff a (hP ha) (lt_of_le_of_ne (hn a (hP ha)).2 (Finset.mem_filter.mp ha).2.symm)
      _ = (3 / 5) * ((∑ a ∈ P, size a) - (P.card : ℝ) / 6) := by
        simp [← Finset.mul_sum, Finset.sum_sub_distrib, div_eq_mul_inv]
      _ ≤ _ := by linarith

private theorem sum_itemWeight {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (A : Finset α) :
    (∑ a ∈ A, itemWeight size d₀ f₁ a) =
      (6 / 5) * (∑ a ∈ A, size a) + ∑ a ∈ A, modifiedBonus size d₀ f₁ a := by
  simp only [itemWeight, Finset.sum_add_distrib, Finset.mul_sum]

/-- Lemma 4.7. A feasible row gains at most `0.5` bonus, or at most `0.3`
if it has no H-item. `huniq` is the explicit at-most-one-H-item premise. -/
theorem weight_le_of_capacity {α : Type*} [DecidableEq α] (size : α → ℝ)
    (d₀ f₁ : Option α) (A : Finset α) (hsize : ∀ a ∈ A, 0 ≤ size a)
    (hcap : (∑ a ∈ A, size a) ≤ 1)
    (hd₀ : ∀ a ∈ A, d₀ = some a → size a ≤ 1 / 2)
    (hf₁ : ∀ a ∈ A, f₁ = some a → 1 / 2 < size a)
    (huniq : ∀ a ∈ A, ∀ b ∈ A, IsHItem size d₀ f₁ a → IsHItem size d₀ f₁ b → a = b) :
    (∑ a ∈ A, itemWeight size d₀ f₁ a) ≤ 17 / 10 ∧
    ((∀ a ∈ A, ¬ IsHItem size d₀ f₁ a) → (∑ a ∈ A, itemWeight size d₀ f₁ a) ≤ 3 / 2) := by
  classical
  let bonus := modifiedBonus size d₀ f₁
  have hlo (B : Finset α) (hB : B ⊆ A) (hBH : ∀ a ∈ B, ¬ IsHItem size d₀ f₁ a) (m : ℕ) :=
    low_bonus_sum_le size bonus B m
      (fun a ha => ⟨hsize a (hB ha), (bonusFloor_nonneg _).trans
        (bonusFloor_le_modifiedBonus _ _ _ _ (hsize a (hB ha)))⟩)
      (fun a ha => low_bonus_le_tenth _ _ _ _ (hBH a ha))
      (fun a ha => low_bonus_le_affine _ _ _ _ (hBH a ha) (hf₁ a (hB ha)))
  have hnone (hH : ∀ a ∈ A, ¬ IsHItem size d₀ f₁ a) :
      (∑ a ∈ A, itemWeight size d₀ f₁ a) ≤ 3 / 2 := by
    have hbonus : (∑ a ∈ A, bonus a) ≤ 3 / 10 := by
      rcases hlo A (fun _ h => h) hH 3 with h | h <;> norm_num at h <;> linarith
    rw [sum_itemWeight]
    change (6 / 5) * (∑ a ∈ A, size a) + ∑ a ∈ A, bonus a ≤ 3 / 2
    linarith
  refine ⟨?_, hnone⟩
  by_cases hh : ∃ a ∈ A, IsHItem size d₀ f₁ a
  · obtain ⟨a, ha, hH⟩ := hh
    have hrest : ∀ b ∈ A.erase a, ¬ IsHItem size d₀ f₁ b := by
      intro b hb hbH
      exact (Finset.mem_erase.mp hb).1 (huniq b (Finset.mem_of_mem_erase hb) a ha hbH hH)
    have hm := hlo (A.erase a) (Finset.erase_subset _ _) hrest 1
    have hs : (∑ b ∈ A.erase a, size b) + size a = ∑ b ∈ A, size b := Finset.sum_erase_add _ _ ha
    have hbs : (∑ b ∈ A.erase a, bonus b) + bonus a = ∑ b ∈ A, bonus b := Finset.sum_erase_add _ _ ha
    have hbonus : (∑ b ∈ A, bonus b) ≤ 1 / 2 := by
      rcases hH with hd | ⟨hhuge, hnotf⟩
      · have hba : bonus a = 2 / 5 - (3 / 5) * (1 / 2 - size a) := by simp [bonus, modifiedBonus, hd]
        have hsa := hd₀ a ha hd
        rcases hm with h | h <;> norm_num at h <;> linarith
      · have hd : d₀ ≠ some a := fun hd => (not_lt_of_ge (hd₀ a ha hd)) hhuge
        have hba : bonus a = 2 / 5 := by
          change modifiedBonus size d₀ f₁ a = 2 / 5
          rw [modifiedBonus, if_neg hd, if_neg hnotf, if_pos hhuge]
        rcases hm with h | h <;> norm_num at h <;> linarith
    rw [sum_itemWeight]
    change (6 / 5) * (∑ b ∈ A, size b) + ∑ b ∈ A, bonus b ≤ 17 / 10
    linarith
  · have h := hnone (fun a ha h => hh ⟨a, ha, h⟩)
    exact h.trans (by norm_num)

private theorem huge_same_row_eq (I : Instance) {k : ℕ} (p : Label I → Fin k)
    (hp : ∀ j, rowLoad I p j ≤ 1) {a b : Label I} (hab : p a = p b)
    (ha : 1 / 2 < I.size a) (hb : 1 / 2 < I.size b) : a = b := by
  classical
  by_contra hn
  have hsub : {a, b} ⊆ (Finset.univ.filter fun c : Label I => p c = p a) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · simp
    · simp [hab]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun c _ _ => (I.size_pos c).le)
  rw [Finset.sum_pair hn] at hsum
  have hc := hp (p a)
  change _ ≤ rowLoad I p (p a) at hsum
  linarith

/-- Definition 4.6's choice of `f₁`: the unique huge label, if any, in the
chosen offline row containing `d₀`. No claim about its BF bin is needed. -/
theorem exists_designated_f1 (I : Instance) {k : ℕ} (p : Label I → Fin k)
    (hp : ∀ j, rowLoad I p j ≤ 1) (d₀ : Option (Label I)) :
    ∃ f₁ : Option (Label I), (∀ a, f₁ = some a → 1 / 2 < I.size a) ∧
      (∀ a b, d₀ = some a → 1 / 2 < I.size b → p a = p b → f₁ = some b) ∧
      ∀ b, f₁ = some b → ∃ a, d₀ = some a ∧ p a = p b := by
  classical
  by_cases h : ∃ a b, d₀ = some a ∧ 1 / 2 < I.size b ∧ p a = p b
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    refine ⟨some b, ?_, ?_, ?_⟩
    · intro c hc
      obtain rfl := Option.some.inj hc
      exact hb
    · intro c d hc hd hcd
      have he : a = c := Option.some.inj (ha.symm.trans hc)
      subst c
      exact congrArg some (huge_same_row_eq I p hp (hab.symm.trans hcd) hb hd)
    · intro c hc
      obtain rfl := Option.some.inj hc
      exact ⟨a, ha, hab⟩
  · exact ⟨none, by simp, fun a b ha hb hab => (h ⟨a, b, ha, hb, hab⟩).elim, by simp⟩

/-- Lemma 4.7 on the real fibers of a feasible offline assignment.
`hco` states exactly how the selected row of `d₀` can contain a huge label. -/
theorem row_weight_le (I : Instance) {k : ℕ} (p : Label I → Fin k)
    (hp : ∀ j, rowLoad I p j ≤ 1) (d₀ f₁ : Option (Label I))
    (hd₀ : ∀ a, d₀ = some a → I.size a ≤ 1 / 2)
    (hf₁ : ∀ a, f₁ = some a → 1 / 2 < I.size a)
    (hco : ∀ a b, d₀ = some a → 1 / 2 < I.size b → p a = p b → f₁ = some b)
    (j : Fin k) :
    let A := Finset.univ.filter (fun a : Label I => p a = j)
    (∑ a ∈ A, itemWeight I.size d₀ f₁ a) ≤ 17 / 10 ∧
    ((∀ a ∈ A, ¬ IsHItem I.size d₀ f₁ a) → (∑ a ∈ A, itemWeight I.size d₀ f₁ a) ≤ 3 / 2) := by
  classical
  dsimp only
  refine weight_le_of_capacity I.size d₀ f₁ _ (fun a _ => (I.size_pos a).le) (hp j)
    (fun a _ => hd₀ a) (fun a _ => hf₁ a) ?_
  intro a ha b hb hHa hHb
  have hab : p a = p b := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
  rcases hHa with hda | ⟨hga, hfa⟩ <;> rcases hHb with hdb | ⟨hgb, hfb⟩
  · exact Option.some.inj (hda.symm.trans hdb)
  · exact (hfb (hco a b hda hgb hab)).elim
  · exact (hfa (hco b a hdb hga hab.symm)).elim
  · exact huge_same_row_eq I p hp hab hga hgb

/-- Global upper half of the charging argument for the chosen optimal packing.
The same `d₀`, `f₁` must be used in the still separate BF-side lower bound. -/
theorem total_weight_le_opt (I : Instance) (p : Label I → Fin (opt I))
    (hp : ∀ j, rowLoad I p j ≤ 1) (d₀ f₁ : Option (Label I))
    (hd₀ : ∀ a, d₀ = some a → I.size a ≤ 1 / 2)
    (hf₁ : ∀ a, f₁ = some a → 1 / 2 < I.size a)
    (hco : ∀ a b, d₀ = some a → 1 / 2 < I.size b → p a = p b → f₁ = some b) :
    (∑ a : Label I, itemWeight I.size d₀ f₁ a) ≤ (17 / 10 : ℝ) * (opt I : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ p (itemWeight I.size d₀ f₁)]
  calc
    _ ≤ ∑ _j : Fin (opt I), (17 / 10 : ℝ) := Finset.sum_le_sum fun j _ =>
      (row_weight_le I p hp d₀ f₁ hd₀ hf₁ hco j).1
    _ = _ := by simp [mul_comm]

end BFAbsolute.DosaSgall
