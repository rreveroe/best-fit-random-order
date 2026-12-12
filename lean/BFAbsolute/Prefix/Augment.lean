import BFAbsolute.Prefix.AugmentedPeak
import BFAbsolute.Prefix.RowFill

namespace BFAbsolute.Prefix

open BFShared BFAbsolute.Cut

noncomputable section

/-- The raw quarter-price increment of a real input label. -/
abbrev raw (I : Instance) (i : Label I) : ℝ := quarterIncrement (I.size i)

/-- Labels assigned to a given row of a fixed optimal packing. -/
def optRow {I : Instance} (f : Label I → Fin (opt I)) (j : Fin (opt I)) : Finset (Label I) :=
  Finset.univ.filter fun i => f i = j

def rowDeficit (I : Instance) (f : Label I → Fin (opt I)) (j : Fin (opt I)) : ℝ :=
  3 / 2 - ∑ i ∈ optRow f j, price (1 / 4) (I.size i)

private theorem rowDeficit_nonneg (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) (j : Fin (opt I)) : 0 ≤ rowDeficit I f j :=
  sub_nonneg.mpr (row_price_le_three_halves (optRow f j) I.size (1 / 4) le_rfl (fun i _ => I.size_pos i) (hf j))

private theorem sum_rowDeficit (I : Instance) (f : Label I → Fin (opt I)) :
    ∑ j, rowDeficit I f j = deficit I := by
  unfold rowDeficit deficit
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have h : (∑ j, ∑ i ∈ optRow f j, price (1 / 4) (I.size i)) = totalPrice I (1 / 4) :=
    Finset.sum_fiberwise Finset.univ f (fun i => price (1 / 4) (I.size i))
  rw [h, mul_comm]

private theorem square_envelope (I : Instance) :
    (∑ i : Label I, raw I i ^ 2) ≤ (opt I : ℝ) * (1 / 4) + deficit I / 6 := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  have h : (∑ j, ∑ i ∈ optRow f j, raw I i ^ 2) = ∑ i : Label I, raw I i ^ 2 :=
    Finset.sum_fiberwise Finset.univ f (fun i => raw I i ^ 2)
  rw [← h]
  calc
    _ ≤ ∑ j : Fin (opt I), (1 / 4 + rowDeficit I f j / 6) := Finset.sum_le_sum fun j _ =>
      quarter_raw_row_squares (optRow f j) I.size (fun i _ => I.size_pos i) (fun i _ => I.size_le_one i) (hf j)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, div_eq_mul_inv, ← Finset.sum_mul, sum_rowDeficit I f]

private theorem filled_real_debits_of_rows (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) (q : Fin (opt I) → ℝ)
    (hfill : ∀ j, (∑ i ∈ optRow f j, (raw I i - rowDebit (optRow f j) (raw I) (rowDeficit I f j) i) ^ 2) ≤ q j) :
    ∃ d : Label I → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) ≤ deficit I ∧
      (∑ i, (raw I i - d i) ^ 2) ≤ ∑ j, q j := by
  let d : Label I → ℝ := fun i => rowDebit (optRow f (f i)) (raw I) (rowDeficit I f (f i)) i
  have hd (j : Fin (opt I)) (i : Label I) (hi : i ∈ optRow f j) :
      d i = rowDebit (optRow f j) (raw I) (rowDeficit I f j) i := by
    have h : f i = j := (Finset.mem_filter.mp hi).2
    dsimp only [d]
    rw [h]
  refine ⟨d, fun i => rowDebit_nonneg _ _ (rowDeficit_nonneg I f hf (f i)) i, ?_, ?_⟩
  · have h : (∑ j, ∑ i ∈ optRow f j, d i) = ∑ i, d i := Finset.sum_fiberwise Finset.univ f d
    rw [← h, ← sum_rowDeficit I f]
    apply Finset.sum_le_sum
    intro j _
    have he : (∑ i ∈ optRow f j, d i) = ∑ i ∈ optRow f j, rowDebit (optRow f j) (raw I) (rowDeficit I f j) i :=
      Finset.sum_congr rfl (hd j)
    rw [he, rowDebit_sum _ _ (rowDeficit_nonneg I f hf j)]
    exact min_le_right _ _
  · have h : (∑ j, ∑ i ∈ optRow f j, (raw I i - d i) ^ 2) = ∑ i, (raw I i - d i) ^ 2 :=
      Finset.sum_fiberwise Finset.univ f (fun i => (raw I i - d i) ^ 2)
    rw [← h]
    apply Finset.sum_le_sum
    intro j _
    have he : (∑ i ∈ optRow f j, (raw I i - d i) ^ 2) =
        ∑ i ∈ optRow f j, (raw I i - rowDebit (optRow f j) (raw I) (rowDeficit I f j) i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hd j i hi]
    rw [he]
    exact hfill j

theorem filled_real_debits (I : Instance) :
    ∃ d : Label I → ℝ, (∀ i, 0 ≤ d i) ∧ (∑ i, d i) ≤ deficit I ∧
      (∑ i, (raw I i - d i) ^ 2) ≤ (opt I : ℝ) * (1 / 4) := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  simpa using filled_real_debits_of_rows I f hf (fun _ => 1 / 4)
    (fun j => quarter_filled_row_squares (optRow f j) I.size (fun i _ => I.size_pos i) (hf j))

/-- A filled real-label envelope `B` which also controls the raw array with
exactly the extra allowance `A/6`. This is what allows paid bands to retain
savings from full-price rows. -/
structure SquareEnvelope (I : Instance) (B : ℝ) where
  debit : Label I → ℝ
  nonneg : ∀ i, 0 ≤ debit i
  sum_le : (∑ i, debit i) ≤ deficit I
  raw_le : (∑ i, raw I i ^ 2) ≤ B + deficit I / 6
  filled_le : (∑ i, (raw I i - debit i) ^ 2) ≤ B

theorem quarter_envelope (I : Instance) : Nonempty (SquareEnvelope I ((opt I : ℝ) * (1 / 4))) := by
  obtain ⟨d, hn, hs, hf⟩ := filled_real_debits I
  exact ⟨⟨d, hn, hs, square_envelope I, hf⟩⟩

/-- Group local real-label square bounds by the assigned optimal row. -/
theorem square_envelope_of_rows (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) (q : Fin (opt I) → ℝ)
    (hraw : ∀ j, (∑ i ∈ optRow f j, raw I i ^ 2) ≤ q j + rowDeficit I f j / 6)
    (hfill : ∀ j, (∑ i ∈ optRow f j, (raw I i - rowDebit (optRow f j) (raw I) (rowDeficit I f j) i) ^ 2) ≤ q j) :
    Nonempty (SquareEnvelope I (∑ j, q j)) := by
  obtain ⟨d, hn, hs, hfilled⟩ := filled_real_debits_of_rows I f hf q hfill
  refine ⟨⟨d, hn, hs, ?_, hfilled⟩⟩
  have he : (∑ j, ∑ i ∈ optRow f j, raw I i ^ 2) = ∑ i : Label I, raw I i ^ 2 :=
    Finset.sum_fiberwise Finset.univ f (fun i => raw I i ^ 2)
  rw [← he]
  calc
    _ ≤ ∑ j, (q j + rowDeficit I f j / 6) := Finset.sum_le_sum fun j _ => hraw j
    _ = _ := by simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, sum_rowDeficit I f]

private theorem raw_sum (I : Instance) : ∑ i : Label I, raw I i = (4 / 3 : ℝ) * volume I - totalPrice I (1 / 4) := by
  change (∑ i : Label I, ((4 / 3 : ℝ) * I.size i - price (1 / 4) (I.size i))) = _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

private theorem lerp_sq (x d θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (x - θ * d) ^ 2 ≤ (1 - θ) * x ^ 2 + θ * (x - d) ^ 2 := by
  have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg d)
  nlinarith only [h]

private theorem debit_split {n m : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    (∑ i : Fin (n + m), Fin.addCases a (fun _ : Fin m => b) i) = (∑ i, a i) + (m : ℝ) * b := by
  rw [Fin.sum_univ_add]
  simp

private theorem split_lift_real {n m : ℕ} (x a : Fin n → ℝ) (b : ℝ) (i : Fin n) :
    liftIncrement x (Fin.addCases a (fun _ : Fin m => b)) (i.castAdd m) = x i - a i := by
  have hi : i.castAdd m = realIn m i := Fin.ext rfl
  rw [hi, liftIncrement_realIn, ← hi, Fin.addCases_left]

private theorem split_lift_virtual {n m : ℕ} (x a : Fin n → ℝ) (b : ℝ) (i : Fin m) :
    liftIncrement x (Fin.addCases a (fun _ : Fin m => b)) (Fin.natAdd n i) = -b := by
  have hi : ¬ (Fin.natAdd n i).val < n := by
    change ¬ n + i.val < n
    omega
  simp only [liftIncrement, realLabel, dif_neg hi, Option.map_none, Option.getD_none, Fin.addCases_right, zero_sub]

/-- Augment a finite signed array using its certified raw and filled envelopes. -/
theorem augment_with_envelope (I : Instance) {B : ℝ} (env : SquareEnvelope I B) (p ε : ℝ) (hp : 0 ≤ p)
    (hb : p * (opt I : ℝ) ≤ deficit I) (hε : 0 < ε) :
    ∃ v : ℕ, ∃ d : Fin (I.n + v) → ℝ, (∀ i, 0 ≤ d i) ∧
      (∑ i, d i) = deficit I - p * (opt I : ℝ) ∧
      (∑ i, liftIncrement (raw I) d i) ≤ -(1 / 6 - p) * (opt I : ℝ) ∧
      (∑ i, liftIncrement (raw I) d i ^ 2) ≤ B + p * (opt I : ℝ) / 6 + ε ∧
      (∀ σ : Equiv.Perm (Fin (I.n + v)), clipped I p (realOrder σ) ≤
        peak (wordStep (fun j => liftIncrement (raw I) d (σ j))) (I.n + v)) := by
  let k : ℝ := opt I
  let A := deficit I
  let b := A - p * k
  let θ := removalFraction A b
  have hA : 0 ≤ A := deficit_nonneg I
  have hb0 : 0 ≤ b := sub_nonneg.mpr hb
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hbA : b ≤ A := sub_le_self _ (mul_nonneg hp hk0)
  obtain ⟨hθ0, hθ1⟩ := removalFraction_bounds hA hb0
  have hθA : θ * A = b := (removalFraction_mul_mass hb0).trans (min_eq_right hbA)
  obtain ⟨r, hr, hrA, hraw, hrsq⟩ := env
  let w := θ * (A - ∑ i, r i)
  have hw : 0 ≤ w := mul_nonneg hθ0 (sub_nonneg.mpr hrA)
  obtain ⟨v, hv⟩ := exists_nat_gt (w ^ 2 / ε)
  have hv' : (0 : ℝ) < (v : ℝ) := (div_nonneg (sq_nonneg _) hε.le).trans_lt hv
  let c := w / (v : ℝ)
  have hc : 0 ≤ c := div_nonneg hw hv'.le
  let a := fun i => θ * r i
  let d : Fin (I.n + v) → ℝ := Fin.addCases a (fun _ : Fin v => c)
  have hda (i : Fin I.n) : d (i.castAdd v) = a i := Fin.addCases_left i
  have hdc (i : Fin v) : d (Fin.natAdd I.n i) = c := Fin.addCases_right i
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [hda]; exact mul_nonneg hθ0 (hr j)
    · rw [hdc]; exact hc
  have hvc : (v : ℝ) * c = w := by
    change (v : ℝ) * (w / v) = w
    rw [mul_comm, div_mul_cancel₀ _ hv'.ne']
  have hbudget : ∑ i, d i = b := by
    change (∑ i : Fin (I.n + v), Fin.addCases a (fun _ : Fin v => c) i) = b
    rw [debit_split, hvc]
    change (∑ i, θ * r i) + w = b
    rw [← Finset.mul_sum]
    dsimp only [w]
    linarith only [hθA, mul_sub θ A (∑ i, r i)]
  let y := liftIncrement (raw I) d
  have hyR (i : Fin I.n) : y (i.castAdd v) = raw I i - a i := split_lift_real (raw I) a c i
  have hyV (i : Fin v) : y (Fin.natAdd I.n i) = -c := split_lift_virtual (raw I) a c i
  have hym : (∑ i, y i) = (∑ i : Label I, raw I i) - b := by
    rw [Fin.sum_univ_add] at hbudget ⊢
    simp only [hyR, hyV, hda, hdc, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hbudget ⊢
    linarith only [hbudget]
  have hyneg : (∑ i, y i) ≤ -(1 / 6 - p) * k := by
    rw [hym, raw_sum I]
    dsimp only [b, A, deficit, k]
    linarith only [volume_le_opt I]
  have hreal : (∑ i : Label I, (raw I i - a i) ^ 2) ≤ B + p * k / 6 := by
    have hθA' : (1 - θ) * A = p * k := by
      dsimp only [b] at hθA
      linarith only [hθA, show (1 - θ) * A = A - θ * A by ring]
    calc
      _ ≤ ∑ i : Label I, ((1 - θ) * raw I i ^ 2 + θ * (raw I i - r i) ^ 2) :=
        Finset.sum_le_sum fun i _ => lerp_sq _ _ _ hθ0 hθ1
      _ = (1 - θ) * (∑ i : Label I, raw I i ^ 2) + θ * ∑ i : Label I, (raw I i - r i) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 - θ) * (B + A / 6) + θ * B :=
        add_le_add (mul_le_mul_of_nonneg_left hraw (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left hrsq hθ0)
      _ = _ := by nlinarith only [hθA']
  have hvirt : (v : ℝ) * (-c) ^ 2 ≤ ε := by
    have hsmall : w ^ 2 < ε * (v : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hv
      rwa [mul_comm] at h
    have he : (v : ℝ) * (-c) ^ 2 = w ^ 2 / (v : ℝ) := by
      dsimp only [c]
      field_simp [hv'.ne']
    rw [he]
    exact ((div_lt_iff₀ hv').mpr hsmall).le
  refine ⟨v, d, hd, hbudget, hyneg, ?_, fun σ => clipped_le_augmented_peak I p v d hd hbudget.le σ⟩
  change (∑ i, y i ^ 2) ≤ B + p * k / 6 + ε
  rw [Fin.sum_univ_add]
  simp only [hyR, hyV, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  exact add_le_add hreal hvirt

/-- ABS-AUG: existence and pointwise coverage with the uniform quarter-price envelope. -/
theorem augment_rows (I : Instance) (p ε : ℝ) (hp : 0 ≤ p)
    (hb : p * (opt I : ℝ) ≤ deficit I) (hε : 0 < ε) :
    ∃ v : ℕ, ∃ d : Fin (I.n + v) → ℝ, (∀ i, 0 ≤ d i) ∧
      (∑ i, d i) = deficit I - p * (opt I : ℝ) ∧
      (∑ i, liftIncrement (raw I) d i) ≤ -(1 / 6 - p) * (opt I : ℝ) ∧
      (∑ i, liftIncrement (raw I) d i ^ 2) ≤ (opt I : ℝ) * (1 / 4 + p / 6) + ε ∧
      (∀ σ : Equiv.Perm (Fin (I.n + v)), clipped I p (realOrder σ) ≤
        peak (wordStep (fun j => liftIncrement (raw I) d (σ j))) (I.n + v)) := by
  obtain ⟨env⟩ := quarter_envelope I
  obtain ⟨v, d, hn, hb', hy, hsq, hpt⟩ := augment_with_envelope I env p ε hp hb hε
  exact ⟨v, d, hn, hb', hy, by linarith only [hsq], hpt⟩

end

end BFAbsolute.Prefix
