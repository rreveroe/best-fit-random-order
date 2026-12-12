import BFAbsolute.Rank78.RowTrim
import Mathlib.Data.Fintype.BigOperators

namespace BFAbsolute.Rank78

open BFAbsolute.Prefix

noncomputable section

/-- Four equal nonnegative coordinates supply the missing eightfold volume.
The number of virtual coordinates is fixed per row, not dependent on time. -/
def filled {A : Type*} (raw : A → ℝ) (vol : ℝ) : A ⊕ Fin 4 → ℝ
  | .inl i => raw i
  | .inr _ => 2*(1-vol)

def rowWeight {A : Type*} [Fintype A] (raw : A → ℝ) (vol δ r : ℝ) : Option (A ⊕ Fin 4) → ℝ :=
  trimmed (filled raw vol) (3*(δ-r))

theorem sum_filled {A : Type*} [Fintype A] (raw : A → ℝ) (vol : ℝ) :
    (∑ i : A ⊕ Fin 4, filled raw vol i) = (∑ i, raw i) + 8*(1-vol) := by
  rw [Fintype.sum_sum_type]
  simp only [filled, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  ring

theorem sum_negPart_filled {A : Type*} [Fintype A] (raw : A → ℝ) {vol : ℝ} (hv : vol ≤ 1) :
    (∑ i : A ⊕ Fin 4, Prefix.negPart (filled raw vol i)) = ∑ i, Prefix.negPart (raw i) := by
  rw [Fintype.sum_sum_type]
  have hp : 0 ≤ 2*(1-vol) := by linarith only [hv]
  simp only [filled, Prefix.negPart, max_eq_right (neg_nonpos.mpr hp), Finset.sum_const_zero, add_zero]

theorem rowWeight_le_raw {A : Type*} [Fintype A] (raw : A → ℝ) (vol δ r : ℝ) (hr : r ≤ δ) (i : A) :
    rowWeight raw vol δ r (some (.inl i)) ≤ raw i :=
  trimmed_some_le _ (by linarith only [hr]) _

/-- This one-row inequality is valid for *every* subset of the augmented
coordinates. No `S` or capacity change depends on the observed clock. -/
theorem rowWeight_prefix {A : Type*} [Fintype A] (raw : A → ℝ) {vol δ r : ℝ}
    (hv : vol ≤ 1) (hr : r ≤ δ) (sel : Option (A ⊕ Fin 4) → Bool) :
    (∑ i : A, if sel (some (.inl i)) then raw i else 0) ≤
      (∑ j, if sel j then rowWeight raw vol δ r j else 0) + 3*(δ-r) := by
  classical
  let S := (Finset.univ : Finset (A ⊕ Fin 4)).filter (fun i => sel (some i))
  have hs := trimmed_subset_bill (filled raw vol) (by linarith only [hr] : 0 ≤ 3*(δ-r)) S (sel none)
  simp only [S, Finset.sum_filter, Fintype.sum_sum_type, filled] at hs
  rw [Fintype.sum_option]
  have hfill : 0 ≤ ∑ a : Fin 4, if sel (some (.inr a)) then 2*(1-vol) else 0 := by
    apply Finset.sum_nonneg
    intro a _
    split
    · linarith only [hv]
    · rfl
  change _ ≤ (if sel none then trimmed (filled raw vol) (3*(δ-r)) none else 0) +
    (∑ j : A ⊕ Fin 4, if sel (some j) then trimmed (filled raw vol) (3*(δ-r)) (some j) else 0) + _
  rw [Fintype.sum_sum_type]
  linarith only [hs,hfill]

/-- Complete one offline row without exceeding the coordinate caps. This
lemma serves both the fee weights (retain zero) and the uncharged weights
(retain an integer portion of this row's price deficit). -/
theorem rowWeight_profile {A : Type*} [Fintype A] (raw : A → ℝ) (vol δ r g : ℝ)
    (hv : 0 ≤ vol ∧ vol ≤ 1) (hr : 0 ≤ r ∧ r ≤ δ) (hg : 0 ≤ g)
    (hsum : ∑ i, raw i = 8*vol - 9 + 3*δ + g)
    (hb : ∀ i, -2 ≤ raw i ∧ raw i ≤ 2) :
    let w := rowWeight raw vol δ r
    (∀ i, -2 ≤ w i ∧ w i ≤ 2) ∧
    (∑ i, w i) = -1+3*r+g ∧
    (∑ i, Prefix.posPart (w i)) = Prefix.posPart ((∑ i, Prefix.negPart (raw i))-1+3*r+g) := by
  have hS : (∑ i, filled raw vol i) = -1+3*δ+g := by
    rw [sum_filled, hsum]
    ring
  have hB (i : A ⊕ Fin 4) : -2 ≤ filled raw vol i ∧ filled raw vol i ≤ 2 := by
    cases i with
    | inl i => exact hb i
    | inr i => change -2 ≤ 2*(1-vol) ∧ 2*(1-vol) ≤ 2; constructor <;> linarith only [hv.1,hv.2]
  obtain ⟨hcoord, _, hsum', hpos⟩ := trimmed_row_profile (filled raw vol) δ r g hr.1 hr.2 hg hS hB
  rw [sum_negPart_filled _ hv.2] at hpos
  exact ⟨hcoord, hsum', hpos⟩

end

end BFAbsolute.Rank78
