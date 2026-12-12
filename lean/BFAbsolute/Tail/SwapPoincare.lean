import BFAbsolute.Prefix.Sampling
import Mathlib.Logic.Equiv.Option

namespace BFAbsolute.Tail

open BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

private abbrev Rest (a : A) := {b : A // b ≠ a}

-- The elementary decomposition from Mathlib.GroupTheory.Perm.Option
-- (Copyright 2021 Eric Wieser, Apache 2.0), using just the Equiv.Option interface.
private theorem optionCongr_swap {B : Type*} [DecidableEq B] (i j : B) :
    (Equiv.swap i j).optionCongr = Equiv.swap (some i) (some j) := by
  ext x
  cases x with
  | none => simp [Equiv.swap_apply_def]
  | some x =>
    by_cases hi : x = i <;> by_cases hj : x = j <;> simp [Equiv.swap_apply_def, hi, hj]

private theorem removeNone_lift {B : Type*} [DecidableEq B] (σ : Equiv.Perm (Option B)) :
    (Equiv.removeNone σ).optionCongr = Equiv.swap none (σ none) * σ := by
  ext1 x
  have : Option.map (⇑(Equiv.removeNone σ)) x = (Equiv.swap none (σ none)) (σ x) := by
    obtain - | x := x
    · simp
    · cases h : σ (some _)
      · simp [Equiv.removeNone_none _ h]
      · have hn : σ (some x) ≠ none := by simp [h]
        have hσn : σ (some x) ≠ σ none := σ.injective.ne (by simp)
        simp [Equiv.removeNone_some _ ⟨_, h⟩, ← h, Equiv.swap_apply_of_ne_of_ne hn hσn]
  simpa using this

private def optionDecompose {B : Type*} [DecidableEq B] :
    Equiv.Perm (Option B) ≃ Option B × Equiv.Perm B where
  toFun σ := (σ none, Equiv.removeNone σ)
  invFun p := Equiv.swap none p.1 * p.2.optionCongr
  left_inv σ := by simp [removeNone_lift, ← mul_assoc]
  right_inv := fun ⟨b, ρ⟩ => by
    have h : Equiv.removeNone (Equiv.swap none b * ρ.optionCongr) = ρ :=
      Equiv.optionCongr_injective (by simp [removeNone_lift, ← mul_assoc])
    simp [h]

-- The first product coordinate is the value in the exposed slot.
private def slotEquiv (a : A) : Equiv.Perm A ≃ A × Equiv.Perm (Rest a) :=
  ((Equiv.optionSubtypeNe a).symm.permCongr.trans optionDecompose).trans
    (Equiv.prodCongr (Equiv.optionSubtypeNe a) (Equiv.refl _))

omit [Fintype A] in
private theorem slotEquiv_fst (a : A) (π : Equiv.Perm A) : (slotEquiv a π).1 = π a := by
  change (Equiv.optionSubtypeNe a) ((Equiv.optionSubtypeNe a).symm (π a)) = π a
  exact Equiv.apply_symm_apply _ _

private def slotPerm (a b : A) (ρ : Equiv.Perm (Rest a)) : Equiv.Perm A :=
  (slotEquiv a).symm (b, ρ)

omit [Fintype A] in
private theorem slotPerm_apply (a b : A) (ρ : Equiv.Perm (Rest a)) : slotPerm a b ρ a = b := by
  rw [← slotEquiv_fst, slotPerm, Equiv.apply_symm_apply]

omit [Fintype A] in
private theorem slotPerm_swap (a b : A) (i j : Rest a) (ρ : Equiv.Perm (Rest a)) :
    slotPerm a b ((Equiv.swap i j).trans ρ) =
      (Equiv.swap i.val j.val).trans (slotPerm a b ρ) := by
  let e := Equiv.optionSubtypeNe a
  have hswap : ((Equiv.swap (some i) (some j)).trans e).toFun =
      (e.trans (Equiv.swap i.val j.val)).toFun := by
    funext y
    have h := DFunLike.congr_fun (Equiv.symm_trans_swap_trans (some i) (some j) e) (e y)
    simpa only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.optionSubtypeNe_some] using h
  ext x
  have hx := congrFun hswap (e.symm x)
  change e (Equiv.swap (some i) (some j) (e.symm x)) =
    Equiv.swap i.val j.val (e (e.symm x)) at hx
  rw [Equiv.apply_symm_apply] at hx
  change e (Equiv.swap none (e.symm b) (((Equiv.swap i j).trans ρ).optionCongr (e.symm x))) =
    e (Equiv.swap none (e.symm b) (ρ.optionCongr (e.symm (Equiv.swap i.val j.val x))))
  rw [← hx, Equiv.symm_apply_apply, ← optionCongr_swap]
  cases h : e.symm x <;> rfl

private theorem expect_slot (a : A) (f : Equiv.Perm A → ℝ) :
    (𝔼 π, f π) = 𝔼 b : A, 𝔼 ρ : Equiv.Perm (Rest a), f (slotPerm a b ρ) := by
  calc
    _ = (𝔼 p : A × Equiv.Perm (Rest a), f ((slotEquiv a).symm p)) :=
      Fintype.expect_equiv (slotEquiv a) _ _ (by simp)
    _ = _ := by
      rw [← Finset.univ_product_univ]
      exact Finset.expect_product' Finset.univ Finset.univ (fun b ρ => f (slotPerm a b ρ))

private theorem card_rest (a : A) : Fintype.card (Rest a) = Fintype.card A - 1 := by
  have h := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at h
  change Fintype.card (Rest a) + 1 = Fintype.card A at h
  omega

private def slotMean (f : Equiv.Perm A → ℝ) (a b : A) : ℝ :=
  𝔼 ρ : Equiv.Perm (Rest a), f (slotPerm a b ρ)

private theorem expect_mul_slot (f : Equiv.Perm A → ℝ) (a : A) (g : A → ℝ) :
    (𝔼 π, f π * g (π a)) = 𝔼 b, slotMean f a b * g b := by
  rw [expect_slot a]
  simp only [slotPerm_apply, slotMean, Finset.expect_mul]

-- The covariance identity also holds for two different population functions.
private theorem mixed_covariance {i j : A} (hij : i ≠ j) (u v : A → ℝ)
    (hv : (∑ b, v b) = 0) (hn : 1 < Fintype.card A) :
    (𝔼 π : Equiv.Perm A, u (π i) * v (π j)) =
      -(𝔼 b, u b * v b) / ((Fintype.card A : ℝ) - 1) := by
  let U := (Finset.univ : Finset A).erase i
  let C (j : A) := 𝔼 π : Equiv.Perm A, u (π i) * v (π j)
  have hsame (b : A) (hb : b ∈ U) : C b = C j := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap j b))
    intro π
    change u (π i) * v (π b) = u (π (Equiv.swap j b i)) * v (π (Equiv.swap j b j))
    rw [Equiv.swap_apply_of_ne_of_ne hij (Finset.mem_erase.mp hb).1.symm, Equiv.swap_apply_left]
  have hcard : (U.card : ℝ) = (Fintype.card A : ℝ) - 1 := by
    simp [U, Nat.cast_sub (show 1 ≤ Fintype.card A by omega)]
  have hp : 0 < (Fintype.card A : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  apply (eq_div_iff hp.ne').mpr
  change C j * _ = _
  calc
    _ = (U.card : ℝ) * C j := by rw [hcard, mul_comm]
    _ = ∑ b ∈ U, C j := by simp [nsmul_eq_mul]
    _ = ∑ b ∈ U, C b := Finset.sum_congr rfl (fun b hb => (hsame b hb).symm)
    _ = (𝔼 π : Equiv.Perm A, -(u (π i) * v (π i))) := by
      dsimp only [C]
      rw [← Finset.expect_sum_comm]
      apply Finset.expect_congr rfl
      intro π _
      have hsum : (∑ b ∈ U, v (π b)) + v (π i) = 0 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        exact (Equiv.sum_comp π v).trans hv
      rw [← Finset.mul_sum, show (∑ b ∈ U, v (π b)) = -v (π i) by linarith only [hsum], mul_neg]
    _ = _ := by rw [Finset.expect_neg_distrib, expect_perm_apply i (fun b => u b * v b)]

private theorem slotProjection_bound (f : Equiv.Perm A → ℝ) (hf : (𝔼 π, f π) = 0)
    (hn : 1 < Fintype.card A) :
    (∑ a : A, (𝔼 b, slotMean f a b ^ 2)) ≤
      (Fintype.card A : ℝ) / ((Fintype.card A : ℝ) - 1) * (𝔼 π, f π ^ 2) := by
  let g := slotMean f
  let G (π : Equiv.Perm A) := ∑ a, g a (π a)
  let S := ∑ a, (𝔼 b, g a b ^ 2)
  let V := 𝔼 π, f π ^ 2
  let n : ℝ := Fintype.card A
  let c := n / (n - 1)
  have hn' : 1 < n := by
    change (1 : ℝ) < (Fintype.card A : ℝ)
    exact_mod_cast hn
  have hd : 0 < n - 1 := sub_pos.mpr hn'
  have hc : 0 < c := div_pos (by linarith only [hn']) hd
  have hzero (a : A) : (∑ b, g a b) = 0 := by
    rw [← Fintype.card_mul_expect]
    change n * (𝔼 b, 𝔼 ρ, f (slotPerm a b ρ)) = 0
    rw [← expect_slot a f, hf, mul_zero]
  have hcross : (𝔼 π, f π * G π) = S := by
    simp only [G, Finset.mul_sum, Finset.expect_sum_comm, expect_mul_slot, S, g, pow_two]
  have hgg (i j : A) : (𝔼 π : Equiv.Perm A, g i (π i) * g j (π j)) =
      ((if i = j then n * (𝔼 b, g i b ^ 2) else 0) - (𝔼 b, g i b * g j b)) / (n - 1) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, expect_perm_apply i (fun b => g i b * g i b), eq_div_iff hd.ne']
      simp only [← pow_two]
      ring
    · rw [if_neg h, mixed_covariance h _ _ (hzero j) hn, zero_sub]
  have hsq (u : A → ℝ) : (∑ i, u i) ^ 2 = ∑ i, ∑ j, u i * u j := by
    rw [pow_two, Finset.sum_mul]; simp only [Finset.mul_sum]
  have hE : (𝔼 π, G π ^ 2) = (n * S - (𝔼 b, (∑ i, g i b) ^ 2)) / (n - 1) := by
    unfold G S
    rw [div_eq_mul_inv]
    simp_rw [hsq, Finset.expect_sum_comm, hgg, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  have hupper : (𝔼 π, G π ^ 2) ≤ c * S := by
    rw [hE, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
    exact sub_le_self _ (Finset.expect_nonneg fun b _ => sq_nonneg _)
  have hnneg : 0 ≤ (𝔼 π, (G π - c * f π) ^ 2) :=
    Finset.expect_nonneg fun π _ => sq_nonneg _
  have hexpand (π : Equiv.Perm A) : (G π - c * f π) ^ 2 =
      G π ^ 2 - (2 * c) * (f π * G π) + c ^ 2 * f π ^ 2 := by ring
  simp only [hexpand, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, hcross] at hnneg
  change 0 ≤ _ - 2 * c * S + c ^ 2 * V at hnneg
  change S ≤ c * V
  apply le_of_mul_le_mul_left (a := c) _ hc
  nlinarith only [hupper, hnneg]

private def swapCost (f : Equiv.Perm A → ℝ) (i j : A) : ℝ :=
  𝔼 π, (f π - f ((Equiv.swap i j).trans π)) ^ 2

private def energy (f : Equiv.Perm A → ℝ) : ℝ := ∑ i, ∑ j, swapCost f i j

private def withinEnergy (f : Equiv.Perm A → ℝ) (a : A) : ℝ :=
  ∑ i : Rest a, ∑ j : Rest a, swapCost f i.val j.val

private theorem swapCost_self (f : Equiv.Perm A → ℝ) (i : A) : swapCost f i i = 0 := by
  simp [swapCost]

private theorem sum_withinEnergy (f : Equiv.Perm A → ℝ) (hn : 1 < Fintype.card A) :
    (∑ a, withinEnergy f a) = ((Fintype.card A : ℝ) - 2) * energy f := by
  have hfilter (a : A) (d : A → ℝ) : (∑ i : Rest a, d i.val) = ∑ i, if i ≠ a then d i else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_bij (fun i _ => i.val)
    · exact fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro b hb
      exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
    · exact fun _ _ => rfl
  have hwithin (a : A) : withinEnergy f a = ∑ i, ∑ j,
      if i ≠ a ∧ j ≠ a then swapCost f i j else 0 := by
    unfold withinEnergy
    calc
      _ = (∑ i : Rest a, ∑ j, if j ≠ a then swapCost f i.val j else 0) :=
        Finset.sum_congr rfl (fun i _ => hfilter a (fun j => swapCost f i.val j))
      _ = _ := ?_
    rw [hfilter a (fun i => ∑ j, if j ≠ a then swapCost f i j else 0)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ≠ a <;> simp [hi]
  simp_rw [hwithin]
  rw [Finset.sum_comm]
  simp only [energy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j
    simp [swapCost_self]
  · let U := ((Finset.univ : Finset A).erase i).erase j
    have hU (a : A) : (i ≠ a ∧ j ≠ a) ↔ a ∈ U := by
      simp [U, ne_comm, and_comm]
    have hcard : (U.card : ℝ) = (Fintype.card A : ℝ) - 2 := by
      have hc : U.card = Fintype.card A - 2 := by
        dsimp [U]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        omega
      rw [hc, Nat.cast_sub (show 2 ≤ Fintype.card A by omega), Nat.cast_ofNat]
    simp_rw [hU]
    rw [← Finset.sum_filter]
    simp [hcard, nsmul_eq_mul]

private def swapVar (f : Equiv.Perm A → ℝ) : ℝ := (𝔼 π, (f π - 𝔼 τ, f τ) ^ 2)

private theorem within_of_poincare (f : Equiv.Perm A → ℝ) (a : A)
    (h : ∀ g : Equiv.Perm (Rest a) → ℝ,
      4 * (Fintype.card (Rest a) : ℝ) * swapVar g ≤ energy g) :
    4 * (Fintype.card (Rest a) : ℝ) *
      ((𝔼 π, f π ^ 2) - (𝔼 b, slotMean f a b ^ 2)) ≤ withinEnergy f a := by
  let g (b : A) := fun ρ => f (slotPerm a b ρ)
  have hv (b : A) : swapVar (g b) = (𝔼 ρ, g b ρ ^ 2) - slotMean f a b ^ 2 := by
    let m := slotMean f a b
    have hex (ρ : Equiv.Perm (Rest a)) : (g b ρ - m) ^ 2 = g b ρ ^ 2 - 2 * m * g b ρ + m ^ 2 := by ring
    change (𝔼 ρ, (g b ρ - m) ^ 2) = _
    simp only [hex, Finset.expect_add_distrib, Finset.expect_sub_distrib,
      ← Finset.mul_expect, Fintype.expect_const]
    change _ - 2 * m * m + m ^ 2 = _ - m ^ 2
    ring
  have hE : (𝔼 b, energy (g b)) = withinEnergy f a := by
    unfold energy withinEnergy
    simp only [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [swapCost, g, slotPerm_swap]
    exact (expect_slot a (fun π => (f π - f ((Equiv.swap i.val j.val).trans π)) ^ 2)).symm
  have hw := Finset.expect_le_expect (s := Finset.univ) (fun b _ => h (g b))
  rw [← Finset.mul_expect, hE] at hw
  simp only [hv, Finset.expect_sub_distrib] at hw
  rw [expect_slot a (fun π => f π ^ 2)]
  exact hw

private theorem univ_pair {B : Type*} [Fintype B] [DecidableEq B] {a b : B}
    (hab : a ≠ b) (h : Fintype.card B = 2) : (Finset.univ : Finset B) = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [h, hab]

private theorem poincare_two (f : Equiv.Perm A → ℝ) (hn : Fintype.card A = 2) :
    4 * (Fintype.card A : ℝ) * swapVar f ≤ energy f := by
  have ha : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let s := Equiv.swap a b
  let e := Equiv.refl A
  have hs : s ≠ e := by
    simpa [s, e] using hab
  have hA := univ_pair hab hn
  have hcard : Fintype.card (Equiv.Perm A) = 2 := by rw [Fintype.card_perm, hn]; rfl
  have hE (g : Equiv.Perm A → ℝ) : (𝔼 π, g π) = (g s + g e) / 2 := by
    rw [Fintype.expect_eq_sum_div_card, univ_pair hs hcard, Finset.sum_pair hs, hcard]
    norm_num
  have hbs : swapCost f b a = swapCost f a b := by
    simp only [swapCost, Equiv.swap_comm b a]
  unfold energy
  simp only [hA, Finset.sum_pair hab, swapCost_self, zero_add, add_zero, hbs]
  unfold swapVar swapCost
  rw [hE, hE, hE]
  simp only [s, e, Equiv.swap_swap, Equiv.trans_refl]
  rw [hn]
  push_cast
  ring_nf
  exact le_rfl

private theorem poincare_by_card (n : ℕ) : ∀ (B : Type u) [Fintype B] [DecidableEq B],
    Fintype.card B = n → ∀ f : Equiv.Perm B → ℝ,
      4 * (Fintype.card B : ℝ) * swapVar f ≤ energy f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B _ _ hB F
    by_cases hsmall : n ≤ 1
    · haveI : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hc (π : Equiv.Perm B) : F π = F (Equiv.refl _) := by
        congr 1
        ext x
        exact Subsingleton.elim _ _
      have hv : swapVar F = 0 := by
        unfold swapVar
        simp only [hc, Fintype.expect_const, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.expect_const_zero]
      rw [hv, mul_zero]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Finset.expect_nonneg fun π _ => sq_nonneg _
    by_cases htwo : n = 2
    · exact poincare_two F (hB.trans htwo)
    have hn : 2 < Fintype.card B := by omega
    let N : ℝ := Fintype.card B
    have hN : 2 < N := by
      change (2 : ℝ) < (Fintype.card B : ℝ)
      exact_mod_cast hn
    let f := fun π => F π - (𝔼 τ, F τ)
    let V := 𝔼 π, f π ^ 2
    let S := ∑ a, (𝔼 b, slotMean f a b ^ 2)
    have hzero : (𝔼 π, f π) = 0 := by
      simp [f, Finset.expect_sub_distrib]
    have hcost : energy f = energy F := by
      unfold energy swapCost
      simp only [f, sub_sub_sub_cancel_right]
    have hwithin (a : B) : 4 * (N - 1) * (V - (𝔼 b, slotMean f a b ^ 2)) ≤ withinEnergy f a := by
      have ha := card_rest a
      have hh := within_of_poincare f a (ih _ (by omega) (Rest a) ha)
      rw [ha, Nat.cast_sub (show 1 ≤ Fintype.card B by omega), Nat.cast_one] at hh
      exact hh
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hwithin a)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      sum_withinEnergy f (by omega)] at hsum
    change 4 * (N - 1) * (N * V - S) ≤ (N - 2) * energy f at hsum
    have hproj : S ≤ N / (N - 1) * V := slotProjection_bound f hzero (by omega)
    have hn1 : 0 < N - 1 := by linarith only [hN]
    rw [div_mul_eq_mul_div, le_div_iff₀ hn1] at hproj
    have hmain : 4 * N * V ≤ energy f := by
      apply le_of_mul_le_mul_left (a := N - 2) _ (sub_pos.mpr hN)
      nlinarith only [hsum, hproj]
    change 4 * N * V ≤ energy F
    rwa [hcost] at hmain

/-- Uniform-permutation Poincaré inequality with ordered slot pairs. The equal-slot
terms vanish, and each unordered transposition is counted twice. -/
theorem permutation_poincare_ordered [Nonempty A] (F : Equiv.Perm A → ℝ) :
    (𝔼 π, (F π - 𝔼 τ, F τ) ^ 2) ≤
      (∑ i : A, ∑ j : A, (𝔼 π, (F π - F ((Equiv.swap i j).trans π)) ^ 2)) /
        (4 * (Fintype.card A : ℝ)) := by
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  apply (le_div_iff₀ (mul_pos (by norm_num) hn)).mpr
  rw [mul_comm]
  exact poincare_by_card (Fintype.card A) A rfl F

#check permutation_poincare_ordered
#print axioms permutation_poincare_ordered

end
end BFAbsolute.Tail
