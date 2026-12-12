import BFAsymptotic.WarmCalendarError

namespace BFAsymptotic.WarmSampling

/-- Multiply back both normalized CDF errors before comparing a block's
coefficient. This bound does not divide by either small-label mass. -/
theorem weighted_threshold_error (p pr F Fr U Ur : ℝ)
    (hF : 0 ≤ F ∧ F ≤ 1) (hU : 0 ≤ U ∧ U ≤ 1) :
    |pr*(Fr-F)| + |pr*(Ur-U)| ≤
      |pr*Fr-p*F| + |pr*Ur-p*U| + 2*|pr-p| := by
  have h₁ := conditional_cdf_mass_error p pr F Fr hF
  have h₂ := conditional_cdf_mass_error p pr U Ur hU
  linarith only [h₁,h₂]

/-- If the conditional mean of the number of new pairs is bounded by half
of the expected small arrivals, a bound on the *mass-weighted* coefficient
error is sufficient. The zero-small case is included and forces c = 0. -/
theorem coefficient_transfer (p H c κr κ δ : ℝ)
    (hH : 0 ≤ H) (hc : 0 ≤ c ∧ c ≤ H*p/2)
    (hweighted : p * |κr-κ| ≤ δ) :
    κ*c-H*δ/2 ≤ κr*c := by
  have hscale := calc
    |(κr-κ)*c| = |κr-κ| * c := by rw [abs_mul,abs_of_nonneg hc.1]
    _ ≤ |κr-κ| * (H*p/2) := mul_le_mul_of_nonneg_left hc.2 (abs_nonneg _)
    _ = (H/2)*(p * |κr-κ|) := by ring
    _ ≤ (H/2)*δ := mul_le_mul_of_nonneg_left hweighted (div_nonneg hH (by norm_num))
  have h := (abs_le.mp hscale).1
  linarith only [h]

theorem zero_share_no_pair (H c : ℝ) (hc : 0 ≤ c ∧ c ≤ H*0/2) : c = 0 := by
  linarith only [hc.1,hc.2]

/-- Complete finite-calendar sum of such coefficient replacements. The
error scales by the deterministic block length, even when the conditional
small masses vanish in some blocks. -/
theorem sum_coefficient_transfer {ι : Type*} [Fintype ι] (H : ℝ)
    (p c κr δ : ι → ℝ) (κ : ℝ) (hH : 0 ≤ H)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ H*p i/2)
    (herr : ∀ i, p i * |κr i-κ| ≤ δ i) :
    κ*(∑ i, c i) - (H/2)*(∑ i, δ i) ≤ ∑ i, κr i*c i := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := coefficient_transfer (p i) H (c i) (κr i) κ (δ i) hH (hc i) (herr i)
  linarith only [h]

/-- Deterministic calendar assembly of conditional block estimates.
`iidGain` and `iidPairs` use the independent extension of the same
policy on the given past. The two finite-mean collision errors and the
mass-weighted coefficient error are separately paid. The coefficient
replacement is applied to the actual block mean, not its iid analogue. -/
theorem calendar_transfer (m H k : ℕ) (hH : 0 < H) (hfull : H*k ≤ m)
    (gain pairs iidGain iidPairs p κr δ e : Fin k → ℝ) (κ : ℝ)
    (hκ : ∀ i, 0 ≤ κr i ∧ κr i ≤ 1)
    (hpair : ∀ i, 0 ≤ pairs i ∧ pairs i ≤ (H:ℝ)*p i/2)
    (hweighted : ∀ i, p i * |κr i-κ| ≤ δ i)
    (hiid : ∀ i, κr i * iidPairs i-e i ≤ iidGain i)
    (hg : ∀ i, |gain i-iidGain i| ≤ (H:ℝ)^3/(m-i.val*H : ℝ))
    (hc : ∀ i, |iidPairs i-pairs i| ≤ (H:ℝ)^3/(m-i.val*H : ℝ)) :
    κ*(∑ i, pairs i) ≤ (∑ i, gain i) + (∑ i, e i) +
      2*(H:ℝ)^2*(∑ j : Fin k, 1/((j.val:ℝ)+1)) + (H:ℝ)/2*(∑ i, δ i) := by
  let β (i : Fin k) := (H:ℝ)^3/(m-i.val*H : ℝ)
  have hPt (i : Fin k) : κ*pairs i ≤ gain i+e i+2*β i+((H:ℝ)/2)*δ i := by
    have hβ : 0 ≤ β i := (abs_nonneg _).trans (hc i)
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (hc i)).1 (hκ i).1
    have hβκ := mul_le_mul_of_nonneg_right (hκ i).2 hβ
    have htrans := coefficient_transfer (p i) H (pairs i) (κr i) κ (δ i) (by positivity) (hpair i) (hweighted i)
    have hg₁ : -(β i) ≤ gain i-iidGain i := (abs_le.mp (hg i)).1
    linarith only [hmul,hβκ,htrans,hg₁,hiid i]
  have hsum : (∑ i, κ*pairs i) ≤ ∑ i, (gain i+e i+2*β i+((H:ℝ)/2)*δ i) :=
    Finset.sum_le_sum (fun i _ => hPt i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  have hβ : (∑ i, β i) ≤ (H:ℝ)^2*(∑ j : Fin k, 1/((j.val:ℝ)+1)) := calendar_collision_sum m H k hH hfull
  linarith only [hsum,hβ]

end BFAsymptotic.WarmSampling
