import BFAbsolute.Cut.Receipts
import Mathlib.Order.Interval.Finset.Nat

namespace BFAbsolute.Cut

open BFShared

noncomputable section

abbrev oldCount (I : Instance) (π : Order I) (q : ℝ) : ℕ :=
  (stateAfter I π (cutTime I π q)).length

def newIndices (I : Instance) (π : Order I) (q : ℝ) : Finset ℕ :=
  Finset.Ico (oldCount I π q) (bins I π)

def lowNew (I : Instance) (π : Order I) (q : ℝ) : Finset ℕ :=
  (newIndices I π q).filter fun b => binUnits I π q b I.n < 2

/-- The half-price debit of the unique new bare medium, if there is one. -/
def debit (I : Instance) (π : Order I) (q : ℝ) : ℝ := ((lowNew I π q).card : ℝ) / 2

def prefixPrice (I : Instance) (π : Order I) (q : ℝ) : ℝ :=
  ∑ j ∈ positions I (cutTime I π q), price q (I.size (π j))

def oldReturnPrice (I : Instance) (π : Order I) (q : ℝ) : ℝ :=
  ∑ j : Fin I.n with cutTime I π q ≤ j.val ∧ destAt I π j < oldCount I π q,
    price q (I.size (π j))

private theorem amount_ge_one (I : Instance) (π : Order I) (q : ℝ) (b : ℕ)
    (hb : b ∈ newIndices I π q) : 1 ≤ binUnits I π q b I.n := by
  obtain ⟨hb0, hb1⟩ := Finset.mem_Ico.mp hb
  obtain ⟨j, hj, hq, _⟩ := new_first_core I π q b hb0 hb1
  have hpos : 0 < priceUnits q (I.size (π j)) := by
    unfold priceUnits
    rw [if_neg (not_le.mpr hq)]
    split <;> omega
  exact hpos.trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (priceUnits q (I.size (π i)))) hj)

theorem lowNew_card_le_one (I : Instance) (π : Order I) (q : ℝ) : (lowNew I π q).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb c hc
  obtain ⟨hb', hbprice⟩ := Finset.mem_filter.mp hb
  obtain ⟨hc', hcprice⟩ := Finset.mem_filter.mp hc
  obtain ⟨hbl, hbu⟩ := Finset.mem_Ico.mp hb'
  obtain ⟨hcl, hcu⟩ := Finset.mem_Ico.mp hc'
  exact congrArg Fin.val (new_low_units_unique I π q ⟨b, hbu⟩ ⟨c, hcu⟩ hbl hcl hbprice hcprice)

theorem debit_eq_zero_or_half (I : Instance) (π : Order I) (q : ℝ) :
    debit I π q = 0 ∨ debit I π q = 1 / 2 := by
  have h := lowNew_card_le_one I π q
  have hc : (lowNew I π q).card = 0 ∨ (lowNew I π q).card = 1 := by omega
  rcases hc with hc | hc <;> simp [debit, hc]

private theorem new_count_units (I : Instance) (π : Order I) (q : ℝ) :
    (newIndices I π q).card * 2 ≤ (∑ b ∈ newIndices I π q, binUnits I π q b I.n) + (lowNew I π q).card := by
  let S := newIndices I π q
  have hl (b : ℕ) (hb : b ∈ S) : 2 ≤ binUnits I π q b I.n + if binUnits I π q b I.n < 2 then 1 else 0 := by
    have h := amount_ge_one I π q b hb
    split <;> omega
  have hs := Finset.sum_le_sum (s := S) hl
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_filter] at hs
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.mul_one] using hs

private theorem new_units_eq (I : Instance) (π : Order I) (q : ℝ) :
    (∑ b ∈ newIndices I π q, binUnits I π q b I.n) =
      ∑ j : Fin I.n with oldCount I π q ≤ destAt I π j, priceUnits q (I.size (π j)) := by
  classical
  let S := Finset.univ.filter fun j : Fin I.n => oldCount I π q ≤ destAt I π j
  let N := newIndices I π q
  have hd (j : Fin I.n) : destAt I π j < bins I π :=
    (destAt_lt I π j).trans_le (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)
  have hg (j : Fin I.n) (hj : j ∈ S) : destAt I π j ∈ N :=
    Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, hd j⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg (fun j => priceUnits q (I.size (π j)))]
  apply Finset.sum_congr rfl
  intro b hb
  have hbl := (Finset.mem_Ico.mp hb).1
  have he : receipts I π b I.n = S.filter (fun j => destAt I π j = b) := by
    ext j
    simp only [mem_receipts, j.isLt, true_and, S, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro rfl
      exact ⟨hbl, rfl⟩
    · exact fun h => h.2.symm
  rw [binUnits, he]

private theorem price_partition (I : Instance) (π : Order I) (q : ℝ) :
    totalPrice I q = prefixPrice I π q + oldReturnPrice I π q +
      ∑ j : Fin I.n with oldCount I π q ≤ destAt I π j, price q (I.size (π j)) := by
  classical
  let f : Fin I.n → ℝ := fun j => price q (I.size (π j))
  have hsum : ∑ j, f j = totalPrice I q := Equiv.sum_comp π (fun i => price q (I.size i))
  let t := cutTime I π q
  let b := oldCount I π q
  have hsplit (j : Fin I.n) : f j =
      ((if j.val < t then f j else 0) +
       (if t ≤ j.val ∧ destAt I π j < b then f j else 0)) +
       (if b ≤ destAt I π j then f j else 0) := by
    by_cases ht : j.val < t
    · have hb : destAt I π j < b := (destAt_lt I π j).trans_le
        (length_mono_between I π (Nat.succ_le_of_lt ht) (cutTime_le I π q))
      simp [ht, not_le.mpr ht, not_le.mpr hb]
    · have ht' := Nat.le_of_not_gt ht
      by_cases hb : b ≤ destAt I π j
      · simp [ht, ht', hb, not_lt_of_ge hb]
      · simp [ht, ht', hb, lt_of_not_ge hb]
  rw [← hsum]
  calc
    ∑ j, f j = ∑ j, (((if j.val < t then f j else 0) +
      (if t ≤ j.val ∧ destAt I π j < b then f j else 0)) + (if b ≤ destAt I π j then f j else 0)) :=
      Finset.sum_congr rfl fun j _ => hsplit j
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
      rfl

/-- ABS-CUT: total price, prefix price and old receipts count every new bin at
least once, except for the unique possible half-price debit. -/
theorem balance (I : Instance) (π : Order I) (q : ℝ) :
    (bins I π : ℝ) ≤ (oldCount I π q : ℝ) + totalPrice I q - prefixPrice I π q - oldReturnPrice I π q + debit I π q := by
  classical
  have hc := new_count_units I π q
  rw [new_units_eq] at hc
  have hReal : ((newIndices I π q).card : ℝ) * 2 ≤
      (↑(∑ j : Fin I.n with oldCount I π q ≤ destAt I π j, priceUnits q (I.size (π j))) : ℝ) + (lowNew I π q).card := by
    exact_mod_cast hc
  have hs : (↑(∑ j : Fin I.n with oldCount I π q ≤ destAt I π j, priceUnits q (I.size (π j))) : ℝ) =
      (∑ j : Fin I.n with oldCount I π q ≤ destAt I π j, price q (I.size (π j))) * 2 := by
    simp only [price, Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
    generalize (∑ j : Fin I.n with oldCount I π q ≤ destAt I π j,
      (priceUnits q (I.size (π j)) : ℝ)) = r
    ring
  have hle : oldCount I π q ≤ bins I π := length_mono_between I π (cutTime_le I π q) le_rfl
  have hcard : ((newIndices I π q).card : ℝ) = (bins I π : ℝ) - oldCount I π q := by
    rw [newIndices, Nat.card_Ico, Nat.cast_sub hle]
  rw [hcard, hs] at hReal
  have hp := price_partition I π q
  unfold debit
  linarith

end

end BFAbsolute.Cut
