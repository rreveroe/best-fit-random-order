import BFAsymptotic.WarmMassTransfer
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

namespace BFAsymptotic.WarmSampling

/-- Passing from a threshold profile to its clipped minimum preserves
its mass-weighted error. `mass` need not admit any uniform lower bound;
zero mass is a genuine case of the theorem. -/
theorem minimum_profile_mass_error {T : Type*} [Nonempty T] (f g : T → ℝ)
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (mass err : ℝ) (hm : 0 ≤ mass) (he : 0 ≤ err)
    (h : ∀ z, mass * |f z-g z| ≤ err) :
    mass * |min 1 (⨅ z, f z)-min 1 (⨅ z, g z)| ≤ err := by
  by_cases hz : mass = 0
  · simpa [hz] using he
  · have hp : 0 < mass := lt_of_le_of_ne hm (Ne.symm hz)
    let d := err/mass
    have hd : 0 ≤ d := div_nonneg he hm
    have hpt (z : T) : |f z-g z| ≤ d := by
      exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using h z)
    have hfg : (⨅ z, f z)-d ≤ ⨅ z, g z := by
      apply le_ciInf
      intro z
      have hf' := ciInf_le hf z
      have hz' := (abs_le.mp (hpt z)).2
      linarith only [hf',hz']
    have hgf : (⨅ z, g z)-d ≤ ⨅ z, f z := by
      apply le_ciInf
      intro z
      have hg' := ciInf_le hg z
      have hz' := (abs_le.mp (hpt z)).1
      linarith only [hg',hz']
    have habs : |min 1 (⨅ z, f z)-min 1 (⨅ z, g z)| ≤ d := by
      apply abs_le.mpr
      by_cases ha : (⨅ z, f z) ≤ 1 <;> by_cases hb : (⨅ z, g z) ≤ 1
      · rw [min_eq_right ha,min_eq_right hb]
        exact ⟨by linarith only [hgf],by linarith only [hfg]⟩
      · rw [min_eq_right ha,min_eq_left (le_of_not_ge hb)]
        exact ⟨by linarith only [hgf,hb],by linarith only [ha,hd]⟩
      · rw [min_eq_left (le_of_not_ge ha),min_eq_right hb]
        exact ⟨by linarith only [hb,hd],by linarith only [hfg,ha]⟩
      · rw [min_eq_left (le_of_not_ge ha),min_eq_left (le_of_not_ge hb)]
        exact ⟨by linarith only [hd],by linarith only [hd]⟩
    calc
      _ ≤ mass*d := mul_le_mul_of_nonneg_left habs hm
      _ = err := by rw [mul_comm]; exact div_mul_cancel₀ _ hz

end BFAsymptotic.WarmSampling
