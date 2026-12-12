import BFAbsolute.Cert.CellArithmetic

namespace BFAbsolute.Cert

open BFAbsolute.Tail

private theorem powerFloor_mono_input (D : ℕ) {u v : ℕ} (huv : u ≤ v) (j : ℕ) :
    powerFloor D u j ≤ powerFloor D v j := by
  induction j with
  | zero => exact huv
  | succ j ih =>
    exact Nat.div_le_div_right (Nat.mul_le_mul ih huv)

/-- Every retained series term is monotone in the integer argument, even with
both stages of flooring (power recurrence and term division). -/
theorem negLogLower_mono_input (D terms : ℕ) {u v : ℕ} (huv : u ≤ v) :
    negLogLower D u terms ≤ negLogLower D v terms := by
  unfold negLogLower
  exact Finset.sum_le_sum fun j _ => Nat.div_le_div_right (powerFloor_mono_input D huv j)

/-- Independently of any comparison with another regime, every rounded
transform entry is positive when its initial scale and total weight are. -/
theorem transformUp_pos_of_sum {A S : Type*} [Fintype A] (w : A → ℕ) {den D : ℕ}
    (hden : 0 < den) (hD : 0 < D) (hw : ∑ a, w a = den)
    (step : S → A → S × Bool) (m : ℕ) (s : S) :
    0 < transformUp w den D step m s := by
  induction m generalizing s with
  | zero => exact hD
  | succ m ih =>
    let X := ∑ a, (w a * hitNumerator (step s a).2) * transformUp w den D step m (step s a).1
    have hX : den ≤ X := by
      rw [← hw]
      apply Finset.sum_le_sum
      intro a _
      have hh : 0 < hitNumerator (step s a).2 := by
        cases (step s a).2 <;> decide
      exact (Nat.le_mul_of_pos_right (w a) hh).trans
        (Nat.le_mul_of_pos_right _ (ih (step s a).1))
    have hceil := le_mul_ceilDiv X (6 * den) (Nat.mul_pos (by decide) hden)
    change 0 < ceilDiv X (6 * den)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hceil
    exact (not_lt_of_ge (hX.trans hceil)) hden

namespace CellArithmetic

/-- Upper bounds on the mass can only weaken the numerical window test.
Positivity of the replacement is separate; it does not follow from order. -/
theorem WindowOK.of_mass_le {n m U V : ℕ} {rate : ℚ}
    (h : WindowOK n m V rate) (hU : 0 < U) (hUV : U ≤ V) : WindowOK n m U rate := by
  obtain ⟨_, hV, hn, hr⟩ := h
  have harg : scale - V ≤ scale - U := by omega
  have hlog := negLogLower_mono_input scale 13 harg
  have hlogQ : (negLogLower scale (scale - V) 13 : ℚ) ≤ negLogLower scale (scale - U) 13 := by
    exact_mod_cast hlog
  have hnum : numeratorQ n m V ≤ numeratorQ n m U := by
    unfold numeratorQ
    exact sub_le_sub_right (div_le_div_of_nonneg_right hlogQ (by norm_num)) _
  exact ⟨hU, hUV.trans hV, hn.trans hnum, hr.trans hnum⟩

theorem mass_pos (b : DeficitBand) (i : Fin 1000) (z : Regime) (m : ℕ) :
    0 < mass b i z m := by
  rw [mass, compactTransform_eq]
  exact transformUp_pos_of_sum _ (roleDen149_pos i) (by decide) (roleWeights149_sum b i) _ _ _

/-- The r2/r3 split changes masks, not any of the rational geometry. -/
theorem geometry_r2_eq_r3 (b : DeficitBand) (i : Fin 1000) (c : Candidate) :
    GeometryOK b i .r2 c = GeometryOK b i .r3 c := by
  rfl

theorem width_r2_eq_r3 (b : DeficitBand) (i : Fin 1000) :
    minWindowWidth (sQ b i .r2) = minWindowWidth (sQ b i .r3) := by
  rfl

/-- The exact contract for route A, without assuming the mass inequality.
Only widths actually tested by the row are needed. -/
theorem row_r3_of_r2_of_mass_le {b : DeficitBand} {i : Fin 1000} {c : Candidate}
    (h : RowOK b i .r2 c)
    (hmass : ∀ m : Fin 43, minWindowWidth (sQ b i .r3) ≤ m.val →
      mass b i .r3 m.val ≤ mass b i .r2 m.val) : RowOK b i .r3 c := by
  refine ⟨(geometry_r2_eq_r3 b i c ▸ h.1), ?_⟩
  intro m hm
  have hm2 : minWindowWidth (sQ b i .r2) ≤ m.val := by rwa [width_r2_eq_r3]
  exact WindowOK.of_mass_le (h.2 m hm2) (mass_pos b i .r3 m.val) (hmass m hm)

end CellArithmetic

section OppositeWords

private def starterNarrow (j : Fin 2) : Fin 6 := if j.val = 0 then 3 else 0
private def mateBroadBroadNarrow (j : Fin 4) : Fin 6 :=
  if j.val = 0 then 4 else if j.val = 3 then 0 else 2

/-- The prefixes have no previous hit, and the closing letters give opposite
strict inequalities. A same-letter, termwise hit-factor simulation cannot
hold in either direction from the initial states. -/
theorem r2_r3_opposite_words :
    (hitCount (tableStep .r2) 2 starterNarrow WaitingBits.empty = 1 ∧
      hitCount (tableStep .r3) 2 starterNarrow WaitingBits.empty = 0) ∧
    (hitCount (tableStep .r2) 4 mateBroadBroadNarrow WaitingBits.empty = 0 ∧
      hitCount (tableStep .r3) 4 mateBroadBroadNarrow WaitingBits.empty = 1) := by
  decide

end OppositeWords

end BFAbsolute.Cert
