import BFAbsolute.Tail.Thinning
import BFAbsolute.Tail.SuffixVariance

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cert
open scoped BigOperators

noncomputable section

def nLower149 (b : DeficitBand) (i : Fin 1000) : ℕ := ⌊coreLower b i * (149 : ℝ)⌋₊

def entropyDebit (n m : ℕ) : ℝ := (5 : ℝ) * (m : ℝ) * ((m : ℝ) - 1) /
  (2 * ((n : ℝ) - m) * ((n : ℝ) - 1))

def roleProbabilityLower (b : DeficitBand) (i : Fin 1000) (r : Fin 6) : ℝ :=
  roleDensity b i (roleEquiv r) / coreUpper i

def thinnedProbability (b : DeficitBand) (i : Fin 1000) (r : Fin 6) : ℝ :=
  if r = 5 then 1 - ∑ c ∈ Finset.univ.erase (5 : Fin 6), roleProbabilityLower b i c else roleProbabilityLower b i r

namespace NearCell

variable {I : Instance} (e : NearCell I)

def coreRole (a : Core (I := I)) : Fin 6 := roleEquiv.symm (e.stock.roleOf a.val)

private theorem coreRole_card {c : Fin 6} :
    (Finset.univ.filter fun a : Core (I := I) => e.coreRole a = c).card = (e.actualRoleLabels (roleEquiv c)).card := by
  let S := Finset.univ.filter fun a : Core (I := I) => e.coreRole a = c
  have he : S.image Subtype.val = e.actualRoleLabels (roleEquiv c) := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have h := (Finset.mem_filter.mp hj).2
      apply Finset.mem_filter.mpr
      exact ⟨j.property, by simpa only [coreRole, Equiv.apply_symm_apply] using congrArg roleEquiv h⟩
    · intro h
      obtain ⟨ha, hr⟩ := Finset.mem_filter.mp h
      refine ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [coreRole, hr, Equiv.symm_apply_apply]
  rw [← he, Finset.card_image_of_injective _ Subtype.val_injective]

theorem coreRole_probability (c : Fin 6) : populationLaw e.coreRole c =
    ((e.actualRoleLabels (roleEquiv c)).card : ℝ) / ((coreLabels I).card : ℝ) := by
  unfold populationLaw popMean categoryHit
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    e.coreRole_card, Fintype.card_coe]

theorem thinned_le_actual (hk : 149 ≤ opt I) (c : Fin 6) (hc : c ≠ 5) :
    thinnedProbability e.band e.index c ≤ populationLaw e.coreRole c := by
  have h : roleEquiv c ≠ .neutral := fun h => hc (roleEquiv.injective (h.trans (rfl : roleEquiv 5 = .neutral).symm))
  rw [thinnedProbability, if_neg hc, e.coreRole_probability]
  exact e.actual_role_ratio_lower hk h

theorem thinned_isLaw (hk : 149 ≤ opt I) : IsLaw (thinnedProbability e.band e.index) := by
  letI : Nonempty (Core (I := I)) := ⟨⟨(Finset.card_pos.mp e.core_card_pos).choose,
    (Finset.card_pos.mp e.core_card_pos).choose_spec⟩⟩
  let S := (Finset.univ : Finset (Fin 6)).erase 5
  let q := thinnedProbability e.band e.index
  let p := populationLaw e.coreRole
  have hP := populationLaw_isLaw e.coreRole
  have he (c : Fin 6) (hc : c ∈ S) : q c = roleProbabilityLower e.band e.index c := by
    unfold q thinnedProbability
    rw [if_neg (Finset.mem_erase.mp hc).1]
  have hsum : (∑ c ∈ S, q c) = ∑ c ∈ S, roleProbabilityLower e.band e.index c := Finset.sum_congr rfl he
  have h5 : q 5 = 1 - ∑ c ∈ S, q c := by
    unfold q thinnedProbability
    rw [if_pos rfl]
    exact congrArg (fun x : ℝ => 1 - x) hsum.symm
  change IsLaw q
  refine ⟨fun c => ?_, ?_⟩
  · by_cases h : c = 5
    · subst c
      rw [h5]
      apply sub_nonneg.mpr
      calc
        _ ≤ ∑ c ∈ S, p c := Finset.sum_le_sum fun c hc => e.thinned_le_actual hk c (Finset.mem_erase.mp hc).1
        _ ≤ ∑ c, p c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun c _ _ => hP.1 c)
        _ = 1 := hP.2
    · rw [he c (Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩)]
      exact div_nonneg (roleDensity_nonneg _ _ _) e.coreUpper_pos.le
  · have h := Finset.sum_erase_add Finset.univ q (Finset.mem_univ (5 : Fin 6))
    change (∑ c ∈ S, q c) + q 5 = ∑ c, q c at h
    rw [← h, h5]
    ring

theorem nLower149_le_core (hk : 149 ≤ opt I) : nLower149 e.band e.index ≤ (coreLabels I).card := by
  unfold nLower149
  apply Nat.floor_le_of_le
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) e.core_lower_pos.le).trans e.core_lower

theorem nLower149_ge (b : DeficitBand) (i : Fin 1000) : 283 ≤ nLower149 b i := by
  unfold nLower149
  apply Nat.le_floor
  change (283 : ℝ) ≤ coreLower b i * 149
  linarith only [coreLower_ge b i]

/-- A fixed window of the actual cores has the certified entropy debit at K.
The smaller numerator-side tilt moment of the true iid law is replaced by the
upper moment from independently thinned roles. -/
theorem cell_window_mean {m : ℕ} (J : Fin m ↪ Core (I := I)) (hk : 149 ≤ opt I)
    (hm : m ≤ 42) (h₁ : 0 < m) :
    let score := fun w : Fin m → Fin 6 => hitCount (tableStep e.regime) m w WaitingBits.empty
    (-Real.log (tiltMoment (iidMass (thinnedProbability e.band e.index)) (5 / 6) score) -
      entropyDebit (nLower149 e.band e.index) m) / (-Real.log (5 / 6)) ≤
      𝔼 π : Equiv.Perm (Core (I := I)), (score (deckWord J e.coreRole π) : ℝ) := by
  letI : Nonempty (Core (I := I)) := ⟨⟨(Finset.card_pos.mp e.core_card_pos).choose,
    (Finset.card_pos.mp e.core_card_pos).choose_spec⟩⟩
  let F := fun w : Fin m → Fin 6 => hitCount (tableStep e.regime) m w WaitingBits.empty
  let n₀ := nLower149 e.band e.index
  let n := Fintype.card (Core (I := I))
  have hN : n₀ ≤ n := by dsimp only [n]; rw [Fintype.card_coe]; exact e.nLower149_le_core hk
  have hK : 283 ≤ n₀ := nLower149_ge _ _
  have ht := window_mean_with_tilt J e.coreRole F (show 1 < n by omega) (show m < n by omega)
  have hpop := populationLaw_isLaw e.coreRole
  have hq := e.thinned_isLaw hk
  have hmono := table_tilt_le_thinned (m := m) _ _ hpop hq (e.thinned_le_actual hk) e.regime
  have hlog := Real.log_le_log (tiltMoment_pos _ _ F (iidMass_isLaw _ hpop m) (by norm_num)) hmono
  have hEnt : entropyDebit n m ≤ entropyDebit n₀ m := by
    have h : (n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN
    have h₀ : (m : ℝ) < (n₀ : ℝ) := by exact_mod_cast (show m < n₀ by omega)
    have h₀' : (1 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (show 1 < n₀ by omega)
    have h₁' : (1 : ℝ) ≤ m := by exact_mod_cast h₁
    unfold entropyDebit
    apply div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr h₁'))
      (mul_pos (mul_pos (by norm_num) (sub_pos.mpr h₀)) (sub_pos.mpr h₀'))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (by norm_num))
      (sub_le_sub_right h _) (sub_nonneg.mpr h₀'.le) (by linarith only [h, h₀])
  have ht' : (-Real.log (tiltMoment (iidMass (populationLaw e.coreRole)) (5 / 6) F) - entropyDebit n m) /
        (-Real.log (5 / 6)) ≤ 𝔼 π : Equiv.Perm (Core (I := I)), (F (deckWord J e.coreRole π) : ℝ) := by
    simpa only [Fintype.card_fin, entropyDebit, n, Nat.cast_ofNat, show (6 : ℝ) - 1 = 5 by norm_num] using ht
  have hpos : 0 ≤ -Real.log (5 / 6 : ℝ) := neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
  have he : -Real.log (tiltMoment (iidMass (thinnedProbability e.band e.index)) (5 / 6) F) - entropyDebit n₀ m ≤
      -Real.log (tiltMoment (iidMass (populationLaw e.coreRole)) (5 / 6) F) - entropyDebit n m := by
    change Real.log (tiltMoment (iidMass (populationLaw e.coreRole)) (5 / 6) F) ≤
      Real.log (tiltMoment (iidMass (thinnedProbability e.band e.index)) (5 / 6) F) at hlog
    linarith only [hlog, hEnt]
  exact (div_le_div_of_nonneg_right he hpos).trans ht'

end NearCell

end

end BFAbsolute.Tail
