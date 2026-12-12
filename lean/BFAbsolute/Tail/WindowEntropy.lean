import BFAbsolute.Tail.DeckWords
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BFAbsolute.Tail

open scoped BigOperators

noncomputable section

variable {A C : Type*} [Fintype A] [Nonempty A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- Product law from the actual role frequencies, before independent thinning. -/
def iidMass {m : ℕ} (p : C → ℝ) (w : Fin m → C) : ℝ := ∏ j, p (w j)

omit [DecidableEq C] in
theorem iidMass_isLaw (p : C → ℝ) (hp : IsLaw p) (m : ℕ) : IsLaw (iidMass (m := m) p) := by
  refine ⟨fun w => Finset.prod_nonneg fun j _ => hp.1 (w j), ?_⟩
  classical
  have h := Fintype.prod_sum (fun (_ : Fin m) (c : C) => p c)
  simpa only [iidMass, hp.2, Finset.prod_const_one] using h.symm

omit [DecidableEq A] [Fintype C] in
private theorem populationLaw_pos_at_label (role : A → C) (a : A) : 0 < populationLaw role (role a) := by
  unfold populationLaw popMean
  rw [Fintype.expect_eq_sum_div_card]
  apply div_pos _ (by exact_mod_cast Fintype.card_pos (α := A))
  exact Finset.sum_pos' (fun x _ => categoryHit_nonneg _ _ _) ⟨a, Finset.mem_univ _, by simp [categoryHit]⟩

omit [Fintype C] in
theorem deckMass_supported {m : ℕ} (J : Fin m ↪ A) (role : A → C) :
    SupportedBy (deckMass J role) (iidMass (populationLaw role)) := by
  intro w hw
  obtain ⟨π, rfl⟩ := pushMass_pos_witness (deckWord J role) w hw
  exact Finset.prod_pos fun _ _ => populationLaw_pos_at_label role _

private theorem entropy_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f g : Y → ℝ) : entropy (f ∘ e) (g ∘ e) = entropy f g :=
  Equiv.sum_comp e fun i => f i * Real.log (f i / g i)

omit [Fintype C] [DecidableEq C] in
private theorem iidMass_snoc {m : ℕ} (p : C → ℝ) (w : Fin m → C) (c : C) :
    iidMass p (Fin.snoc w c) = iidMass p w * p c := by
  unfold iidMass
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Entropy decomposes into the previous exact role word and its conditional
next-symbol law. The law is not factored as an iid distribution on the left. -/
theorem deck_entropy_succ {m : ℕ} (J : Fin (m + 1) ↪ A) (role : A → C) (hm : m < Fintype.card A) :
    entropy (deckMass J role) (iidMass (populationLaw role)) =
      entropy (deckMass (beforeLast J) role) (iidMass (populationLaw role)) +
      𝔼 π : Equiv.Perm A, entropy (remainingLaw (deckSites (beforeLast J)) role π) (populationLaw role) := by
  let K := beforeLast J
  let p := deckMass K role
  let q := iidMass (m := m) (populationLaw role)
  let e : ((Fin m → C) × C) ≃ (Fin (m + 1) → C) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (m + 1) => C))
  let r := afterWordLaw (m := m) role
  have hp : deckMass J role ∘ e = fun w : (Fin m → C) × C => p w.1 * r w.1 w.2 := by
    funext w
    exact deckMass_snoc J role w.1 w.2
  have hq : iidMass (m := m + 1) (populationLaw role) ∘ e = fun w : (Fin m → C) × C => q w.1 * populationLaw role w.2 := by
    funext w
    exact iidMass_snoc (populationLaw role) w.1 w.2
  rw [← entropy_comp_equiv e, hp, hq, entropy_chain p q r (fun _ => populationLaw role)
    (deckMass_isLaw K role) (deckMass_supported K role) (afterWordLaw_isLaw K role hm) (afterWordLaw_supported K role hm)]
  change entropy p q + (∑ w, pushMass (deckWord K role) w * entropy (r w) (populationLaw role)) = _
  rw [pushMass_expect (deckWord K role) (fun w => entropy (r w) (populationLaw role))]
  simp only [r, afterWordLaw_eq_remaining, p, q, K]

private def depletionTerm (N k j : ℕ) : ℝ := (j : ℝ) * ((k : ℝ) - 1) / (((N : ℝ) - j) * ((N : ℝ) - 1))

theorem deck_entropy_sum_bound {m : ℕ} (J : Fin m ↪ A) (role : A → C) (hn : 1 < Fintype.card A)
    (hm : m < Fintype.card A) :
    entropy (deckMass J role) (iidMass (populationLaw role)) ≤
      ∑ j ∈ Finset.range m, depletionTerm (Fintype.card A) (Fintype.card C) j := by
  induction m with
  | zero =>
    have h₁ (w : Fin 0 → C) : deckMass J role w = 1 := by
      unfold deckMass pushMass eventMean
      have h (π : Equiv.Perm A) : deckWord J role π = w := Subsingleton.elim _ _
      simp [onEvent, h]
    have h₂ (w : Fin 0 → C) : iidMass (populationLaw role) w = 1 := by simp [iidMass]
    simp [entropy, h₁, h₂]
  | succ m ih =>
    rw [deck_entropy_succ J role (by omega), Finset.sum_range_succ]
    apply add_le_add (ih (beforeLast J) (by omega))
    have h := depletion_entropy_le (deckSites (beforeLast J)) role hn (by simpa only [deckSites_card] using (show m < Fintype.card A by omega))
    simpa only [deckSites_card, depletionTerm] using h

private theorem sum_nat_as_real (m : ℕ) : (∑ j ∈ Finset.range m, (j : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- ABS-T-KL: finite-window KL cost using the number of roles, never the
number of distinguishable population labels. -/
theorem window_entropy {m : ℕ} (J : Fin m ↪ A) (role : A → C) (hn : 1 < Fintype.card A)
    (hm : m < Fintype.card A) :
    entropy (deckMass J role) (iidMass (populationLaw role)) ≤
      (((Fintype.card C : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1)) /
        (2 * ((Fintype.card A : ℝ) - m) * ((Fintype.card A : ℝ) - 1)) := by
  letI : Nonempty C := (inferInstance : Nonempty A).map role
  have hc : 0 ≤ (Fintype.card C : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := C))
  have hv : 0 < (Fintype.card A : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hn)
  have hm' : (m : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast hm
  let B := ((Fintype.card A : ℝ) - m) * ((Fintype.card A : ℝ) - 1)
  have hB : 0 < B := mul_pos (sub_pos.mpr hm') hv
  apply (deck_entropy_sum_bound J role hn hm).trans
  calc
    _ ≤ ∑ j ∈ Finset.range m, (j : ℝ) * ((Fintype.card C : ℝ) - 1) / B := by
      apply Finset.sum_le_sum
      intro j hj
      have hh : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
      exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hc) hB
        (mul_le_mul_of_nonneg_right (sub_le_sub_left hh _) hv.le)
    _ = _ := by
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_nat_as_real]
      change (m * ((m : ℝ) - 1) / 2 * ((Fintype.card C : ℝ) - 1)) / B = _
      dsimp only [B]
      rw [div_eq_mul_inv]
      field_simp [hv.ne', (sub_pos.mpr hm').ne']

/-- Numerical application to one marginal window. Choice of the other
windows and any guard is irrelevant to this expectation. -/
theorem window_mean_with_tilt {m : ℕ} (J : Fin m ↪ A) (role : A → C) (score : (Fin m → C) → ℕ)
    (hn : 1 < Fintype.card A) (hm : m < Fintype.card A) :
    (-Real.log (tiltMoment (iidMass (populationLaw role)) (5 / 6) score) -
      (((Fintype.card C : ℝ) - 1) * (m : ℝ) * ((m : ℝ) - 1)) /
        (2 * ((Fintype.card A : ℝ) - m) * ((Fintype.card A : ℝ) - 1))) / (-Real.log (5 / 6)) ≤
      𝔼 π : Equiv.Perm A, (score (deckWord J role π) : ℝ) := by
  have hh := tilted_mean_lower (deckMass J role) (iidMass (populationLaw role)) score (5 / 6) _
    (deckMass_isLaw J role) (iidMass_isLaw (populationLaw role) (populationLaw_isLaw role) m)
    (deckMass_supported J role) (by norm_num) (by norm_num) (window_entropy J role hn hm)
  refine hh.trans_eq ?_
  exact pushMass_expect (deckWord J role) (fun w => (score w : ℝ))

end

end BFAbsolute.Tail
