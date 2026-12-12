import BFAbsolute.Cert.Log

namespace BFAbsolute.Tail

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Real mass on a finite type. Zero-mass summands of relative entropy have
value zero; every theorem that compares logs checks the support direction. -/
def IsLaw (p : A → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1

def SupportedBy (p q : A → ℝ) : Prop := ∀ a, 0 < p a → 0 < q a

def entropy (p q : A → ℝ) : ℝ := ∑ a, p a * Real.log (p a / q a)

def chiSquared (p q : A → ℝ) : ℝ := ∑ a, (p a - q a) ^ 2 / q a

private theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with he | hp'
  · rw [← he, zero_mul, zero_sub]
    exact neg_nonpos.mpr hq
  have hq' := h hp'
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp
  have he : p * (q / p) = q := by rw [mul_comm, div_mul_cancel₀ _ hp'.ne']
  rw [mul_sub, mul_one, he] at hl
  rw [Real.log_div hq'.ne' hp'.ne'] at hl
  rw [Real.log_div hp'.ne' hq'.ne']
  linarith only [hl]

/-- Gibbs' inequality, including zero coordinates in either law. -/
theorem entropy_nonneg (p q : A → ℝ) (hp : IsLaw p) (hq : IsLaw q) (h : SupportedBy p q) : 0 ≤ entropy p q := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ => gibbs_term (hp.1 a) (hq.1 a) (h a)
  rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at hs
  exact hs

private theorem chi_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * Real.log (p / q) ≤ (p - q) + (p - q) ^ 2 / q := by
  rcases hq.eq_or_lt with he | hq'
  · have hp0 : p = 0 := le_antisymm (le_of_not_gt (fun hh => (h hh).ne' he.symm)) hp
    simp [hp0, ← he]
  have hr : p * (p / q - 1) = (p - q) + (p - q) ^ 2 / q := by
    field_simp [hq'.ne']; ring
  rw [← hr]
  rcases hp.eq_or_lt with he | hp'
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp' hq')) hp

/-- The per-history KL cost is controlled by the conditional chi-squared cost. -/
theorem entropy_le_chiSquared (p q : A → ℝ) (hp : IsLaw p) (hq : IsLaw q) (h : SupportedBy p q) :
    entropy p q ≤ chiSquared p q := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ => chi_term (hp.1 a) (hq.1 a) (h a)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, zero_add] at hs
  exact hs

/-- Finite chain rule: zero marginal mass gives no conditional contribution,
so no choice of a conditional distribution is required on those histories. -/
theorem entropy_chain (p q : A → ℝ) (r s : A → B → ℝ) (hp : IsLaw p) (hq : SupportedBy p q)
    (hr : ∀ a, 0 < p a → IsLaw (r a)) (hs : ∀ a, 0 < p a → SupportedBy (r a) (s a)) :
    entropy (fun a : A × B => p a.1 * r a.1 a.2) (fun a => q a.1 * s a.1 a.2) =
      entropy p q + ∑ a, p a * entropy (r a) (s a) := by
  unfold entropy
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rcases (hp.1 a).eq_or_lt with he | ha
  · simp [← he]
  · have hb := hq a ha
    have he (b : B) : p a * r a b * Real.log (p a * r a b / (q a * s a b)) =
        (p a * Real.log (p a / q a)) * r a b + p a * (r a b * Real.log (r a b / s a b)) := by
      rcases ((hr a ha).1 b).eq_or_lt with h₀ | h₁
      · simp [← h₀]
      · have h₂ := hs a ha b h₁
        rw [mul_div_mul_comm, Real.log_mul (div_ne_zero ha.ne' hb.ne') (div_ne_zero h₁.ne' h₂.ne')]
        ring
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, (hr a ha).2, mul_one]

/-- Exponential transform of a score under a probability law. -/
def tiltMoment (q : A → ℝ) (c : ℝ) (score : A → ℕ) : ℝ := ∑ a, q a * c ^ score a

theorem tiltMoment_pos (q : A → ℝ) (c : ℝ) (score : A → ℕ) (hq : IsLaw q) (hc : 0 < c) :
    0 < tiltMoment q c score := by
  have hex : ∃ a, 0 < q a := by
    by_contra! h
    have hz : ∑ a, q a = 0 := Finset.sum_eq_zero fun a _ => le_antisymm (h a) (hq.1 a)
    linarith only [hq.2, hz]
  obtain ⟨a, ha⟩ := hex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hq.1 j) (pow_nonneg hc.le _)) ⟨a, Finset.mem_univ _, mul_pos ha (pow_pos hc _)⟩

/-- Entropy-to-mean transfer for a negative exponential tilt. It is a finite
law inequality, not a claim of independence of distinct windows. -/
theorem tilted_mean_lower (p q : A → ℝ) (score : A → ℕ) (c E : ℝ)
    (hp : IsLaw p) (hq : IsLaw q) (hs : SupportedBy p q) (hc : 0 < c) (hc' : c < 1)
    (hE : entropy p q ≤ E) :
    (-Real.log (tiltMoment q c score) - E) / (-Real.log c) ≤ ∑ a, p a * (score a : ℝ) := by
  let Z := tiltMoment q c score
  let t := fun a => q a * c ^ score a / Z
  have hZ : 0 < Z := tiltMoment_pos q c score hq hc
  have ht : IsLaw t := ⟨fun a => div_nonneg (mul_nonneg (hq.1 a) (pow_nonneg hc.le _)) hZ.le, by
    dsimp only [t]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hZ.ne'⟩
  have ht' : SupportedBy p t := fun a ha => div_pos (mul_pos (hs a ha) (pow_pos hc _)) hZ
  have heq : entropy p t = entropy p q + (-Real.log c) * (∑ a, p a * (score a : ℝ)) + Real.log Z := by
    have he (a : A) : p a * Real.log (p a / t a) =
        (p a * Real.log (p a / q a) + (-Real.log c) * (p a * (score a : ℝ))) + p a * Real.log Z := by
      rcases (hp.1 a).eq_or_lt with h₀ | h₁
      · simp [← h₀]
      · have hq' := hs a h₁
        rw [Real.log_div h₁.ne' (ht' a h₁).ne', Real.log_div h₁.ne' hq'.ne']
        dsimp only [t]
        rw [Real.log_div (mul_ne_zero hq'.ne' (pow_ne_zero _ hc.ne')) hZ.ne', Real.log_mul hq'.ne' (pow_ne_zero _ hc.ne'), Real.log_pow]
        ring
    unfold entropy
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
  have hg := entropy_nonneg p t hp ht ht'
  rw [heq] at hg
  have hlog : 0 < -Real.log c := neg_pos.mpr (Real.log_neg hc hc')
  apply (div_le_iff₀ hlog).mpr
  change -Real.log Z - E ≤ _
  linarith only [hg, hE]

end

end BFAbsolute.Tail
