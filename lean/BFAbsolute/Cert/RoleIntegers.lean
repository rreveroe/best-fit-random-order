import BFAbsolute.Tail.CheckedWindowMean

namespace BFAbsolute.Cert

open BFShared BFAbsolute.Tail

/-- Integer numerator of the triple density, in thousandths. -/
def tripleUnits (b : DeficitBand) (i : Fin 1000) : ℕ := 1000 - 2 * b.ends.2 - (i.val + 1)

/-- A common denominator includes a factor five (the LT fraction). Multiplying
all weights by the same factor leaves the rounded transform unchanged. -/
def roleDen149 (i : Fin 1000) : ℕ := 10 * 149 * (3000 - i.val)

def nonneutralWeight (b : DeficitBand) (i : Fin 1000) (j : Fin 6) : ℕ :=
  let t := tripleUnits b i * 149
  match j.val with
  | 0 => 5 * t
  | 1 => 5 * (t - 1000)
  | 2 => 5 * t
  | 3 => 4 * i.val * 149
  | 4 => 6 * i.val * 149
  | _ => 0

def roleWeights149 (b : DeficitBand) (i : Fin 1000) (j : Fin 6) : ℕ :=
  if j = 5 then roleDen149 i - ∑ c : Fin 6, nonneutralWeight b i c else nonneutralWeight b i j

theorem roleDen149_pos (i : Fin 1000) : 0 < roleDen149 i := by
  unfold roleDen149
  have := i.isLt
  omega

private theorem cast_sub_max (x y : ℕ) : ((x - y : ℕ) : ℝ) = max ((x : ℝ) - y) 0 := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hxy : x ≤ y := by omega
    rw [Nat.sub_eq_zero_of_le hxy, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast hxy))]

theorem tripleUnits_eq (b : DeficitBand) (i : Fin 1000) : (tripleUnits b i : ℝ) / 1000 = tripleLower b i := by
  have h₀ : 2 * b.ends.2 ≤ 1000 := by cases b <;> decide
  unfold tripleUnits tripleLower DeficitBand.cap cellUpper
  rw [cast_sub_max, Nat.cast_sub h₀]
  push_cast
  rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (by norm_num), zero_mul]
  congr 1
  ring

theorem roleDen149_eq (i : Fin 1000) : (roleDen149 i : ℝ) = (10 * 149 * 1000 : ℝ) * coreUpper i := by
  have hi : i.val ≤ 3000 := by have := i.isLt; omega
  unfold roleDen149 coreUpper cellLower
  push_cast [Nat.cast_sub hi]
  ring

private theorem cap_weight_bound (b : DeficitBand) (i : Fin 1000) : (∑ j : Fin 6, nonneutralWeight b i j) ≤ roleDen149 i := by
  rw [Fin.sum_univ_six]
  let w := tripleUnits b i * 149
  change 5 * w + 5 * (w - 1000) + 5 * w + 4 * i.val * 149 + 6 * i.val * 149 + 0 ≤ _
  have ht : tripleUnits b i ≤ 1000 - (i.val + 1) := by unfold tripleUnits; omega
  have hi := i.isLt
  dsimp only [w, roleDen149]
  omega

theorem roleWeights149_sum (b : DeficitBand) (i : Fin 1000) : ∑ j : Fin 6, roleWeights149 b i j = roleDen149 i := by
  let S := (Finset.univ : Finset (Fin 6)).erase 5
  have h : (∑ j ∈ S, roleWeights149 b i j) = ∑ j ∈ S, nonneutralWeight b i j := by
    exact Finset.sum_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
  have hS : (∑ j ∈ S, nonneutralWeight b i j) = ∑ j, nonneutralWeight b i j := by
    have he := Finset.sum_erase_add Finset.univ (nonneutralWeight b i) (Finset.mem_univ (5 : Fin 6))
    change (∑ j ∈ S, nonneutralWeight b i j) + 0 = _ at he
    rwa [Nat.add_zero] at he
  have hz : roleWeights149 b i 5 = roleDen149 i - ∑ j, nonneutralWeight b i j := if_pos rfl
  have ha := Finset.sum_erase_add Finset.univ (roleWeights149 b i) (Finset.mem_univ (5 : Fin 6))
  change (∑ j ∈ S, roleWeights149 b i j) + roleWeights149 b i 5 = _ at ha
  rw [← ha, h, hS, hz]
  exact Nat.add_sub_of_le (cap_weight_bound b i)

/-- The final two role columns use factors 4 and 6, not rounded item counts. -/
theorem nonneutralWeight_eq_probability (b : DeficitBand) (i : Fin 1000) (j : Fin 6) (hj : j ≠ 5) :
    (nonneutralWeight b i j : ℝ) / roleDen149 i = roleProbabilityLower b i j := by
  let U := coreUpper i
  let v := (tripleUnits b i : ℝ)
  have hU : 0 < U := by
    have hi : (i.val : ℝ) < 1000 := by exact_mod_cast i.isLt
    dsimp only [U, coreUpper, cellLower]
    linarith
  have hden : (roleDen149 i : ℝ) = 1490000 * U := by
    have h := roleDen149_eq i
    norm_num at h
    exact h
  have hv : tripleLower b i = v / 1000 := (tripleUnits_eq b i).symm
  have hb : ((tripleUnits b i * 149 - 1000 : ℕ) : ℝ) = max (v * 149 - 1000) 0 := by
    rw [cast_sub_max]
    push_cast
    rfl
  have hmax : max (v * 149 - 1000) 0 / (298000 : ℝ) = max (v / 1000 / 2 - 1 / (2 * 149)) 0 := by
    rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (298000 : ℝ)⁻¹), zero_mul]
    congr 1
    ring
  fin_cases j
  · simp only [nonneutralWeight, Nat.cast_mul, Nat.cast_ofNat, roleProbabilityLower, roleEquiv, roleDensity, hv, hden]
    change (5 * (v * 149)) / (1490000 * U) = (v / 1000 / 2) / U
    field_simp [hU.ne']; ring
  · simp only [nonneutralWeight, Nat.cast_mul, Nat.cast_ofNat, hb, roleProbabilityLower, roleEquiv, roleDensity, hv, hden]
    rw [← hmax]
    change 5 * max (v * 149 - 1000) 0 / (1490000 * U) = (max (v * 149 - 1000) 0 / 298000) / U
    field_simp [hU.ne']; ring
  · simp only [nonneutralWeight, Nat.cast_mul, Nat.cast_ofNat, roleProbabilityLower, roleEquiv, roleDensity, hv, hden]
    change (5 * (v * 149)) / (1490000 * U) = (v / 1000 / 2) / U
    field_simp [hU.ne']; ring
  · simp only [nonneutralWeight, Nat.cast_mul, Nat.cast_ofNat, roleProbabilityLower, roleEquiv, roleDensity, cellLower, hden]
    change (4 * (i.val : ℝ) * 149) / (1490000 * U) = (2 / 5 * ((i.val : ℝ) / 1000)) / U
    field_simp [hU.ne']; ring
  · simp only [nonneutralWeight, Nat.cast_mul, Nat.cast_ofNat, roleProbabilityLower, roleEquiv, roleDensity, cellLower, hden]
    change (6 * (i.val : ℝ) * 149) / (1490000 * U) = (3 / 5 * ((i.val : ℝ) / 1000)) / U
    field_simp [hU.ne']; ring
  · exact (hj rfl).elim

/-- The integer role weights match all the independently thinned probabilities,
including the residual neutral mass, in every numerical cell. -/
theorem roleWeights149_eq (b : DeficitBand) (i : Fin 1000) (j : Fin 6) :
    (roleWeights149 b i j : ℝ) / roleDen149 i = thinnedProbability b i j := by
  let c := (roleDen149 i : ℝ)
  let S := (Finset.univ : Finset (Fin 6)).erase 5
  let q := fun r : Fin 6 => (roleWeights149 b i r : ℝ) / c
  have hpos : 0 < c := by change (0 : ℝ) < (roleDen149 i : ℝ); exact_mod_cast roleDen149_pos i
  have he (r : Fin 6) (hr : r ≠ 5) : q r = roleProbabilityLower b i r := by
    change (roleWeights149 b i r : ℝ) / c = _
    rw [roleWeights149, if_neg hr]
    exact nonneutralWeight_eq_probability b i r hr
  change q j = _
  by_cases hj : j = 5
  · subst j
    rw [thinnedProbability, if_pos rfl]
    have h : (∑ r, q r) = 1 := by
      dsimp only [q]
      rw [← Finset.sum_div, ← Nat.cast_sum, roleWeights149_sum, div_self hpos.ne']
    have htot := Finset.sum_erase_add Finset.univ q (Finset.mem_univ (5 : Fin 6))
    change (∑ r ∈ S, q r) + q 5 = _ at htot
    have hs : (∑ r ∈ S, q r) = ∑ r ∈ S, roleProbabilityLower b i r :=
      Finset.sum_congr rfl (fun r hr => he r (Finset.mem_erase.mp hr).1)
    rw [h, hs] at htot
    linarith only [htot]
  · rw [thinnedProbability, if_neg hj]
    exact he j hj

/-- Relate the committed integer scale and role columns to the actual suffix
mean. The checker must prove each of the per-window inequalities in `check`. -/
theorem table149_window_rate_sound {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I)
    (rate : ℝ) (hRate : 0 ≤ rate)
    (check : ∀ m, minWindowWidth e.suffixLength149 ≤ m → m ≤ 42 →
      let c := roleWeights149 e.band e.index
      let den := roleDen149 e.index
      let scale : ℕ := 1000000000000
      0 < e.upperWindowMass c den scale m ∧ e.upperWindowMass c den scale m ≤ scale ∧
        0 ≤ e.checkedWindowNumerator c den scale m ∧
        rate ≤ e.checkedWindowNumerator c den scale m / (tiltUpper * (m : ℝ))) :
    (suffixFraction e.band e.index e.regime - 1 / 149) * rate * (opt I : ℝ) ≤
      permMean I (fun π => (e.suffixScore π : ℝ)) :=
  e.score_mean_of_checked_rate hk (roleWeights149 e.band e.index) (roleDen149 e.index) 1000000000000
    (roleDen149_pos e.index) (by decide) rate hRate (roleWeights149_eq e.band e.index) check

end BFAbsolute.Cert
