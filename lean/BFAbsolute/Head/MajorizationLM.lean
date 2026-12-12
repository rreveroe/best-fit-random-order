import BFAbsolute.Head.FullPrefix
import BFAbsolute.Head.MajorizationPeak
import BFAbsolute.Head.MajorizationPadding

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

/-- Labelled comparison word with `k` occurrences of each of `p`, `a`, `b`.
The first component of the product indexes the three value classes. -/
def lmComparisonWord (k : ℕ) (p a b : ℝ) (i : Fin (3 * k)) : ℝ :=
  threeEntryRow (0 : Fin 3) 1 2 p a b (finProdFinEquiv.symm i).1

private def lmActual (I : Instance) (r : ℝ) (i : Label I) : ℝ :=
  r * I.size i - price (1 / 3) (I.size i)

private def lmFill (I : Instance) (pack : Label I → Fin (opt I)) (r : ℝ)
    (j : Fin (opt I)) : ℝ := r * (1 - rowLoad I pack j)

private abbrev LMRow {I : Instance} (pack : Label I → Fin (opt I)) (j : Fin (opt I)) :=
  {i : Label I // pack i = j} ⊕ Fin 3

private def lmRow (I : Instance) (pack : Label I → Fin (opt I)) (r : ℝ)
    (j : Fin (opt I)) : LMRow pack j → ℝ :=
  Sum.elim (fun i => lmActual I r i.1) (fun t => if t = 0 then lmFill I pack r j else 0)

private def lmRowTarget {I : Instance} (pack : Label I → Fin (opt I)) (r : ℝ)
    (j : Fin (opt I)) : LMRow pack j → ℝ :=
  Sum.elim (fun _ => 0) (threeEntryRow (0 : Fin 3) 1 2 (r / 6) (r / 2 - 1) (r / 3 - 1 / 2))

private theorem lm_row_mem_orbitHull (I : Instance) (pack : Label I → Fin (opt I))
    (hpack : ∀ j, rowLoad I pack j ≤ 1)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3 / 2) (j : Fin (opt I)) :
    lmRow I pack r j ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (LMRow pack j) =>
      lmRowTarget pack r j ∘ σ) := by
  let s := Finset.univ.filter fun i : Label I => pack i = j
  have hs (i : Label I) : i ∈ s ↔ pack i = j := by simp [s]
  have hv : ∑ i ∈ s, I.size i ≤ 1 := hpack j
  have hp : ∑ i ∈ s, priceUnits (1 / 3) (I.size i) = 3 :=
    full_third_opt_units I pack hpack hfull j
  obtain ⟨hf, hfl, ht, hl, hpos⟩ := full_third_prefix_bounds s I.size
    (fun i _ => I.size_pos i) hv hp hr hr'
  change 0 ≤ lmFill I pack r j at hf
  change r / 2 - 1 ≤ lmFill I pack r j at hfl
  change (∑ i ∈ s, lmActual I r i) + lmFill I pack r j = r - 3 / 2 at ht
  change ∀ i ∈ s, r / 2 - 1 ≤ lmActual I r i at hl
  change (∑ i ∈ s, max (lmActual I r i) 0) + lmFill I pack r j ≤ r / 6 at hpos
  have htar : lmRowTarget pack r j =
      threeEntryRow (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (r / 6) (r / 2 - 1) (r / 3 - 1 / 2) := by
    funext i
    cases i <;> simp [lmRowTarget, threeEntryRow]
  rw [htar]
  refine mem_orbitHull_threeEntryRow
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (Sum.inr.inj h))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (Sum.inr.inj h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (Sum.inr.inj h)) ?_ ?_ ?_
  · rw [Fintype.sum_sum_type]
    simp only [lmRow, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_subtype s hs,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith only [ht]
  · intro i
    cases i with
    | inl i => exact hl i.1 ((hs i.1).mpr i.2)
    | inr i =>
      change r / 2 - 1 ≤ if i = 0 then lmFill I pack r j else 0
      split
      · exact hfl
      · linarith only [hr']
  · rw [Fintype.sum_sum_type]
    have hvirtual (i : Fin 3) :
        max (if i = 0 then lmFill I pack r j else 0) 0 =
          if i = 0 then lmFill I pack r j else 0 := by
      split <;> simp [max_eq_left hf]
    simp only [lmRow, Sum.elim_inl, Sum.elim_inr, hvirtual,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_subtype s hs (fun i => max (lmActual I r i) 0)]
    exact hpos

/-- The right block contains three comparison slots per row; the left block
contains the original labels. No augmented BF instance is constructed. -/
private def lmLayout (I : Instance) (pack : Label I → Fin (opt I)) :
    Fin (I.n + 3 * opt I) ≃ Σ j, LMRow pack j :=
  finSumFinEquiv.symm.trans <|
    ((Equiv.sigmaFiberEquiv pack).symm.sumCongr
      (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm))).trans
        (Equiv.sigmaSumDistrib _ _).symm

private def lmVirtual (I : Instance) (pack : Label I → Fin (opt I)) (r : ℝ)
    (t : Fin (3 * opt I)) : ℝ :=
  let uv : Fin 3 × Fin (opt I) := finProdFinEquiv.symm t
  if uv.1 = 0 then lmFill I pack r uv.2 else 0

private theorem lm_global_mem_orbitHull (I : Instance) (pack : Label I → Fin (opt I))
    (hpack : ∀ j, rowLoad I pack j ≤ 1)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3 / 2) :
    Fin.addCases (lmActual I r) (lmVirtual I pack r) ∈ convexHull ℝ (Set.range fun
      σ : Equiv.Perm (Fin (I.n + 3 * opt I)) =>
        Fin.addCases (fun _ : Label I => 0)
          (lmComparisonWord (opt I) (r / 6) (r / 2 - 1) (r / 3 - 1 / 2)) ∘ σ) := by
  let e := lmLayout I pack
  have he₁ (i : Label I) : e (Fin.castAdd (3 * opt I) i) = ⟨pack i, Sum.inl ⟨i, rfl⟩⟩ := by
    simp only [e, lmLayout, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have he₂ (i : Fin (3 * opt I)) : e (Fin.natAdd I.n i) =
      ⟨(finProdFinEquiv.symm i : Fin 3 × Fin (opt I)).2, Sum.inr (finProdFinEquiv.symm i).1⟩ := by
    simp only [e, lmLayout, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hx : (fun j => lmRow I pack r (e j).1 (e j).2) =
      Fin.addCases (lmActual I r) (lmVirtual I pack r) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left]
      exact congrArg (fun s : Σ j, LMRow pack j => lmRow I pack r s.1 s.2) (he₁ j)
    | right j =>
      rw [Fin.addCases_right]
      exact congrArg (fun s : Σ j, LMRow pack j => lmRow I pack r s.1 s.2) (he₂ j)
  have hy : (fun j => lmRowTarget pack r (e j).1 (e j).2) =
      Fin.addCases (fun _ : Label I => 0)
        (lmComparisonWord (opt I) (r / 6) (r / 2 - 1) (r / 3 - 1 / 2)) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left]
      exact congrArg (fun s : Σ j, LMRow pack j => lmRowTarget pack r s.1 s.2) (he₁ j)
    | right j =>
      rw [Fin.addCases_right]
      exact congrArg (fun s : Σ j, LMRow pack j => lmRowTarget pack r s.1 s.2) (he₂ j)
  have h := mem_orbitHull_of_rows_equiv e (lmRow I pack r) (lmRowTarget pack r)
    (lm_row_mem_orbitHull I pack hpack hfull hr hr')
  rw [hx, hy] at h
  exact h

private theorem peakFunctional_coord_mono {n : ℕ} {φ : ℝ → ℝ} (hm : Monotone φ)
    {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) : peakFunctional φ x ≤ peakFunctional φ y := by
  apply Finset.expect_le_expect
  intro σ _
  apply hm
  refine (Finset.sup'_le_iff ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ _).2 ?_
  intro t ht
  have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  refine le_trans ?_ (height_le_peak (wordStep (fun j => y (σ j))) ht')
  rw [height_wordStep_eq_sum_cast _ ht', height_wordStep_eq_sum_cast _ ht']
  exact Finset.sum_le_sum fun i _ => h _

private theorem peakFunctional_reindex {m n : ℕ} (φ : ℝ → ℝ)
    (e : Fin m ≃ Fin n) (y : Fin n → ℝ) : peakFunctional φ (y ∘ e) = peakFunctional φ y := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_fin] at h
  subst m
  exact peakFunctional_permute φ y e

private theorem peakFunctional_zero_prefix {n v : ℕ} (φ : ℝ → ℝ) (z : Fin v → ℝ) :
    peakFunctional φ (Fin.addCases (fun _ : Fin n => 0) z) = peakFunctional φ z := by
  let e : Fin (v + n) ≃ Fin (n + v) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  let y : Fin (n + v) → ℝ := Fin.addCases (fun _ : Fin n => 0) z
  change peakFunctional φ y = peakFunctional φ z
  have he : y ∘ e = Fin.addCases z (fun _ : Fin n => 0) := by
    funext j
    induction j using Fin.addCases with
    | left j => simp [y, e]
    | right j => simp [y, e]
  rw [← peakFunctional_reindex φ e y, he, peakFunctional_zero_pad]

/-- ABS-H-LM: at full third-price, the actual cut peak with a uniformly
labelled order is dominated for every nondecreasing convex observable by the
comparison peak on `opt I` copies of each of `r/6`, `r/2−1`, `r/3−1/2`.
The proof fills unused volume on one formal label per row; the other two
formal labels add zero to the original word. -/
theorem full_peak (I : Instance)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 3 / 2) {φ : ℝ → ℝ}
    (hm : Monotone φ) (hc : ConvexOn ℝ Set.univ φ) :
    permMean I (fun π => φ (maxPrefix I π (1 / 3) r)) ≤
      peakFunctional φ (lmComparisonWord (opt I) (r / 6) (r / 2 - 1) (r / 3 - 1 / 2)) := by
  obtain ⟨pack, hpack⟩ := (opt_spec I).2.1
  have hactual : permMean I (fun π => φ (maxPrefix I π (1 / 3) r)) =
      peakFunctional φ (lmActual I r) := by
    rw [permMean_eq_expect, peakFunctional]
    apply Finset.expect_congr rfl
    intro σ _
    exact congrArg φ (peak_eq_cut_maxPrefix I σ (1 / 3) r).symm
  rw [hactual]
  have hmemb := lm_global_mem_orbitHull I pack hpack hfull hr hr'
  calc
    _ = peakFunctional φ (Fin.addCases (lmActual I r) (fun _ : Fin (3 * opt I) => 0)) :=
      (peakFunctional_zero_pad _ _).symm
    _ ≤ peakFunctional φ (Fin.addCases (lmActual I r) (lmVirtual I pack r)) := by
      apply peakFunctional_coord_mono hm
      intro i
      induction i using Fin.addCases with
      | left i => simp
      | right i =>
        simp only [Fin.addCases_right, lmVirtual]
        split
        · exact mul_nonneg hr (sub_nonneg.mpr (hpack _))
        · exact le_rfl
    _ ≤ _ := peakFunctional_le_of_orbitHull hm hc hmemb
    _ = _ := peakFunctional_zero_prefix φ _

/-- Six-box parameter choice (valid for any number of full-price rows). -/
theorem full_peak_four_thirds (I : Instance)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    {φ : ℝ → ℝ} (hm : Monotone φ) (hc : ConvexOn ℝ Set.univ φ) :
    permMean I (fun π => φ (maxPrefix I π (1 / 3) (4 / 3))) ≤
      peakFunctional φ (lmComparisonWord (opt I) (4 / 18) (-6 / 18) (-1 / 18)) := by
  have h := full_peak I hfull (r := 4 / 3) (by norm_num) (by norm_num) hm hc
  norm_num at h ⊢
  exact h

/-- Eight-box parameter choice (valid for any number of full-price rows). -/
theorem full_peak_eighteen_thirteenths (I : Instance)
    (hfull : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ))
    {φ : ℝ → ℝ} (hm : Monotone φ) (hc : ConvexOn ℝ Set.univ φ) :
    permMean I (fun π => φ (maxPrefix I π (1 / 3) (18 / 13))) ≤
      peakFunctional φ (lmComparisonWord (opt I) (6 / 26) (-8 / 26) (-1 / 26)) := by
  have h := full_peak I hfull (r := 18 / 13) (by norm_num) (by norm_num) hm hc
  norm_num at h ⊢
  exact h

end

end BFAbsolute.Head
