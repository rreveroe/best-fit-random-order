import BFAbsolute.Cert.CompactTransform
import BFAbsolute.Tail.JointVariance
import BFAbsolute.Tail.ScoreScale
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

namespace BFAbsolute.Cert.CellArithmetic

open BFShared BFAbsolute.Tail

abbrev scale : ℕ := 1000000000000
abbrev quota : ℚ := 79 / 100
abbrev guard : ℚ := 3 / 2
abbrev target : ℚ := 1 / 100000

def payQ (b : DeficitBand) : ℚ := (b.ends.1 : ℚ) / 1000
def capQ (b : DeficitBand) : ℚ := (b.ends.2 : ℚ) / 1000
def lowerQ (i : Fin 1000) : ℚ := (i.val : ℚ) / 1000
def upperQ (i : Fin 1000) : ℚ := ((i.val : ℚ) + 1) / 1000
def coreQ (b : DeficitBand) (i : Fin 1000) : ℚ :=
  max (2 * (1 - 2 * capQ b)) (3 * (1 - 2 * capQ b) - upperQ i)
def coreHiQ (i : Fin 1000) : ℚ := 3 - lowerQ i

def largeQ (b : DeficitBand) (i : Fin 1000) : ℚ := min 1 (upperQ i + 2 * capQ b)
def tripleQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ :=
  if z = .r4 ∨ z = .r7 then 0 else max (1 - 2 * capQ b - upperQ i) 0

def highQ (i : Fin 1000) (z : Regime) : ℚ :=
  if usesHighLarge z then (3 / 5) * lowerQ i else 0

def signedQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ :=
  largeQ b i - (4 / 3) * highQ i z - (2 / 3) * tripleQ b i z

def meanQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ :=
  let q := signedQ b i z
  1 + q / (if 0 ≤ q then coreQ b i else coreHiQ i)

def secondQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ :=
  (largeQ b i - (8 / 9) * highQ i z) / coreQ b i +
    if z = .r4 ∨ z = .r7 then 0 else 4 / 27

def fractionQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ := quota / meanQ b i z
def nQ (b : DeficitBand) (i : Fin 1000) : ℕ := ⌊coreQ b i * 149⌋₊
def sQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℕ := ⌊fractionQ b i z * 149⌋₊

def prefixQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ :=
  ((7 / 12 + (upperQ i + 2 * capQ b) / 6 - (2 / 9) * tripleQ b i z) / 3 + payQ b / 6) /
    (1 / 3 - 2 * payQ b)

def alphaQ (b : DeficitBand) (i : Fin 1000) (z : Regime) (rate : ℚ) : ℚ :=
  (fractionQ b i z - 1 / 149) * rate

def scoreVarianceQ (g : ℚ) (n : ℕ) (a : ℚ) : ℚ := (4 * a + 16 * a ^ 2 / g) / (1 - 16 / n)
def weightVarianceQ (b : DeficitBand) (i : Fin 1000) (z : Regime) : ℚ :=
  let f := fractionQ b i z
  f * secondQ b i z * (1 - (f - 2 / 149) / coreHiQ i) / 9

def entropyQ (n m : ℕ) : ℚ := 5 * (m : ℚ) * ((m : ℚ) - 1) / (2 * ((n : ℚ) - m) * ((n : ℚ) - 1))
abbrev tiltQ : ℚ := 1 / 6 + 1 / (2 * 6 ^ 2) + 1 / (3 * 6 ^ 2 * (6 - 1))

def mass (b : DeficitBand) (i : Fin 1000) (z : Regime) (m : ℕ) : ℕ :=
  compactTransform z (roleWeights149 b i) (roleDen149 i) scale m

def numeratorQ (n m U : ℕ) : ℚ := (negLogLower scale (scale - U) 13 : ℚ) / scale - entropyQ n m

def WindowOK (n m U : ℕ) (rate : ℚ) : Prop :=
  0 < U ∧ U ≤ scale ∧ 0 ≤ numeratorQ n m U ∧ rate * (tiltQ * m) ≤ numeratorQ n m U

instance (n m U : ℕ) (rate : ℚ) : Decidable (WindowOK n m U rate) := by
  unfold WindowOK
  infer_instance

/-- Only the rate and three square-root upper bounds are supplied as candidates. -/
structure Candidate where
  rate : ℚ
  rootV : ℚ
  rootH : ℚ
  rootFinal : ℚ

def Candidate.joint (c : Candidate) : ℚ := (c.rootV + c.rootH) ^ 2

def breakBaseQ (p a : ℚ) : ℚ := (1 - quota) / 3 - a - 2 * p

def breakQ (p a : ℚ) : ℚ := breakBaseQ p a + 2 * (guard - 1) / 149

def gapQ (p a E r : ℚ) : ℚ := p + (a - (r - breakQ p a) / 2) / 2 - (guard + E) / 149

def RootOK (x r : ℚ) : Prop := 0 ≤ x ∧ 0 ≤ r ∧ x ≤ r ^ 2

instance (x r : ℚ) : Decidable (RootOK x r) := by
  unfold RootOK
  infer_instance

/-- Window checks are kept separate so each finite comparison can be replayed in
bounded chunks. No check below uses a real-valued decision procedure. -/
def GeometryOK (b : DeficitBand) (i : Fin 1000) (z : Regime) (c : Candidate) : Prop :=
  let g := coreQ b i
  let n := nQ b i
  let f := fractionQ b i z
  let lo := minWindowWidth (sQ b i z)
  let a := alphaQ b i z c.rate
  let E := prefixQ b i z
  0 < g ∧ 0 < coreHiQ i ∧ 0 < meanQ b i z ∧ 42 < n ∧ 0 < f ∧ f ≤ g ∧
    0 < 1 / 3 - 2 * payQ b ∧ 1 ≤ lo ∧ lo ≤ 42 ∧ 0 < c.rate ∧ c.rate ≤ 1 ∧
    0 < a ∧ 0 ≤ E ∧
    RootOK (scoreVarianceQ g n a) c.rootV ∧
    RootOK (weightVarianceQ b i z) c.rootH ∧
    RootOK (breakQ (payQ b) a ^ 2 + c.joint / 149) c.rootFinal ∧
    target < gapQ (payQ b) a E c.rootFinal

instance (b : DeficitBand) (i : Fin 1000) (z : Regime) (c : Candidate) :
    Decidable (GeometryOK b i z c) := by
  unfold GeometryOK
  infer_instance

def WindowsOK (b : DeficitBand) (i : Fin 1000) (z : Regime) (c : Candidate) : Prop :=
  ∀ m : Fin 43, minWindowWidth (sQ b i z) ≤ m.val →
    WindowOK (nQ b i) m.val (mass b i z m.val) c.rate

instance (b : DeficitBand) (i : Fin 1000) (z : Regime) (c : Candidate) :
    Decidable (WindowsOK b i z c) := by
  unfold WindowsOK
  infer_instance

def RowOK (b : DeficitBand) (i : Fin 1000) (z : Regime) (c : Candidate) : Prop :=
  GeometryOK b i z c ∧ WindowsOK b i z c

instance (b : DeficitBand) (i : Fin 1000) (z : Regime) (c : Candidate) :
    Decidable (RowOK b i z c) := by
  unfold RowOK
  infer_instance

/- Exact bridges to the real parameters in the endpoint proof. -/

@[simp] theorem castPay (b : DeficitBand) : (payQ b : ℝ) = b.pay := by
  simp [payQ, DeficitBand.pay]

@[simp] theorem castCore (b : DeficitBand) (i : Fin 1000) : (coreQ b i : ℝ) = coreLower b i := by
  simp [coreQ, coreLower, capQ, DeficitBand.cap, upperQ, cellUpper]

@[simp] theorem castCoreHi (i : Fin 1000) : (coreHiQ i : ℝ) = coreUpper i := by
  simp [coreHiQ, coreUpper, lowerQ, cellLower]

@[simp] theorem castLarge (b : DeficitBand) (i : Fin 1000) : (largeQ b i : ℝ) = largeUpper b i := by
  simp [largeQ, largeUpper, upperQ, cellUpper, capQ, DeficitBand.cap]

@[simp] theorem castTriple (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (tripleQ b i z : ℝ) = cellTripleLower b i z := by
  cases z <;> simp [tripleQ, cellTripleLower, clampedRegime, capQ, DeficitBand.cap, upperQ, cellUpper]

@[simp] theorem castHigh (i : Fin 1000) (z : Regime) : (highQ i z : ℝ) = highLargeLower i z := by
  cases z <;> simp [highQ, highLargeLower, usesHighLarge, lowerQ, cellLower]

@[simp] theorem castSigned (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (signedQ b i z : ℝ) = signedNumerator b i z := by
  simp [signedQ, signedNumerator]

@[simp] theorem castMean (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (meanQ b i z : ℝ) = signedMeanUpper b i z := by
  have h : 0 ≤ signedQ b i z ↔ 0 ≤ signedNumerator b i z := by rw [← castSigned]; exact_mod_cast Iff.rfl
  by_cases hs : 0 ≤ signedQ b i z
  · simp [meanQ, signedMeanUpper, hs, h.mp hs]
  · simp [meanQ, signedMeanUpper, hs, mt h.mpr hs]

@[simp] theorem castSecond (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (secondQ b i z : ℝ) = signedSecondUpper b i z := by
  cases z <;> simp [secondQ, signedSecondUpper, clampedRegime, squareNumerator]

@[simp] theorem castFraction (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (fractionQ b i z : ℝ) = suffixFraction b i z := by
  simp [fractionQ, suffixFraction]

private theorem floorCast (q : ℚ) : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
  by_cases h : 0 ≤ q
  · have hh := (Nat.floor_eq_iff h).mp (rfl : ⌊q⌋₊ = ⌊q⌋₊)
    exact (Nat.floor_eq_iff (by exact_mod_cast h)).mpr
      ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
  · rw [Nat.floor_of_nonpos (by exact_mod_cast le_of_not_ge h), Nat.floor_of_nonpos (le_of_not_ge h)]

@[simp] theorem nQ_eq (b : DeficitBand) (i : Fin 1000) : nQ b i = nLower149 b i := by
  rw [nQ, nLower149, ← floorCast]
  simp

@[simp] theorem sQ_eq {I : Instance} (e : NearCell I) : sQ e.band e.index e.regime = e.suffixLength149 := by
  rw [sQ, NearCell.suffixLength149, ← floorCast]
  simp

@[simp] theorem castPrefix (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (prefixQ b i z : ℝ) = bandPrefixCost b i z := by
  simp [prefixQ, bandPrefixCost, freePrefixCost, upperQ, cellUpper, capQ, DeficitBand.cap]

@[simp] theorem castAlpha (b : DeficitBand) (i : Fin 1000) (z : Regime) (rate : ℚ) :
    (alphaQ b i z rate : ℝ) = (suffixFraction b i z - 1 / 149) * (rate : ℝ) := by
  simp [alphaQ]

@[simp] theorem castWeightVariance (b : DeficitBand) (i : Fin 1000) (z : Regime) :
    (weightVarianceQ b i z : ℝ) = suffixVarianceUpper b i z := by
  simp [weightVarianceQ, suffixVarianceUpper]

@[simp] theorem castScoreVariance (g : ℚ) (n : ℕ) (a : ℚ) :
    (scoreVarianceQ g n a : ℝ) = (4 * (a : ℝ) + 16 * (a : ℝ) ^ 2 / (g : ℝ)) / (1 - 16 / (n : ℝ)) := by
  simp [scoreVarianceQ]

@[simp] theorem castEntropy (n m : ℕ) : (entropyQ n m : ℝ) = entropyDebit n m := by
  simp [entropyQ, entropyDebit]

private theorem castTilt : (tiltQ : ℝ) = tiltUpper := by simp [tiltQ, tiltUpper]

private theorem castNumerator (n m U : ℕ) :
    (numeratorQ n m U : ℝ) = (negLogLower scale (scale - U) 13 : ℝ) / scale - entropyDebit n m := by
  simp [numeratorQ]

private theorem castRoot {x r : ℚ} (h : RootOK x r) : Real.sqrt (x : ℝ) ≤ (r : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

private theorem mass_eq {I : Instance} (e : NearCell I) (m : ℕ) :
    mass e.band e.index e.regime m = e.upperWindowMass (roleWeights149 e.band e.index) (roleDen149 e.index) scale m :=
  compactTransform_eq _ _ _ _ _

/-- The checked window rates lower-bound the mean of the actual suffix score. -/
theorem RowOK.scoreMean {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I) {c : Candidate}
    (h : RowOK e.band e.index e.regime c) :
    (alphaQ e.band e.index e.regime c.rate : ℝ) * (opt I : ℝ) ≤
      permMean I (fun π => (e.suffixScore π : ℝ)) := by
  obtain ⟨hc, hw⟩ := h
  dsimp only [GeometryOK] at hc
  obtain ⟨_, _, _, _, _, _, _, hlo, _, hr, _⟩ := hc
  rw [castAlpha]
  apply table149_window_rate_sound e hk (c.rate : ℝ) (by exact_mod_cast hr.le)
  intro m hm hh
  have hw' := hw ⟨m, by omega⟩ (by simpa only [sQ_eq] using hm)
  obtain ⟨hu, hU, hn, hrm⟩ := hw'
  simp only [mass_eq e] at hu hU
  refine ⟨hu, hU, ?_, ?_⟩
  · have hn' : 0 ≤ (numeratorQ (nQ e.band e.index) m (mass e.band e.index e.regime m) : ℝ) := by exact_mod_cast hn
    simpa only [castNumerator, nQ_eq, mass_eq, NearCell.checkedWindowNumerator] using hn'
  · have hm' : 0 < m := by rw [sQ_eq] at hlo; omega
    have htilt : (0 : ℝ) < tiltUpper := by norm_num [tiltUpper]
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm'
    apply (le_div_iff₀ (mul_pos htilt hmr)).mpr
    have hrm' : ((c.rate * (tiltQ * (m : ℚ)) : ℚ) : ℝ) ≤
        (numeratorQ (nQ e.band e.index) m (mass e.band e.index e.regime m) : ℝ) := by exact_mod_cast hrm
    simpa only [Rat.cast_mul, Rat.cast_natCast, castTilt, castNumerator, nQ_eq, mass_eq,
      NearCell.checkedWindowNumerator] using hrm'

/-- Numerical variance enclosure; this does not prove a variance bound on the score. -/
theorem GeometryOK.jointBound {b : DeficitBand} {i : Fin 1000} {z : Regime} {c : Candidate}
    (h : GeometryOK b i z c) :
    (Real.sqrt (scoreVarianceQ (coreQ b i) (nQ b i) (alphaQ b i z c.rate) : ℝ) +
      Real.sqrt (suffixVarianceUpper b i z)) ^ 2 ≤ (c.joint : ℝ) := by
  dsimp only [GeometryOK] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hV, hH, _⟩ := h
  have hH' := castRoot hH
  rw [castWeightVariance] at hH'
  simpa only [Candidate.joint, Rat.cast_pow, Rat.cast_add] using
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (add_le_add (castRoot hV) hH') 2

/-- Directed rational saving at the endpoint. The analytic cost is bounded by
an upper certificate for the final square root, even at a negative break. -/
theorem GeometryOK.gap_le_endpoint {b : DeficitBand} {i : Fin 1000} {z : Regime} {c : Candidate}
    (h : GeometryOK b i z c) :
    (gapQ (payQ b) (alphaQ b i z c.rate) (prefixQ b i z) c.rootFinal : ℝ) ≤
      b.pay + (alphaQ b i z c.rate : ℝ) / 2 -
      endpointCost (bandPrefixCost b i z)
        ((1 - 79 / 100) / 3 - (alphaQ b i z c.rate : ℝ) - 2 * b.pay) (c.joint : ℝ) (1 / 149) := by
  dsimp only [GeometryOK] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hf, _⟩ := h
  have hb : (breakQ (payQ b) (alphaQ b i z c.rate) : ℝ) =
      (1 - 79 / 100) / 3 - (alphaQ b i z c.rate : ℝ) - 2 * b.pay + 1 / 149 := by
    push_cast [breakQ, breakBaseQ, castPay]
    norm_num
  have hf' := castRoot hf
  simp only [Rat.cast_add, Rat.cast_pow, div_eq_mul_inv, Rat.cast_mul, Rat.cast_inv, Rat.cast_ofNat, hb] at hf'
  simp only [gapQ, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
    castPay, castPrefix, hb]
  unfold endpointCost loss
  simp only [div_eq_mul_inv, one_mul] at ⊢
  linarith only [hf']

theorem GeometryOK.endpoint {b : DeficitBand} {i : Fin 1000} {z : Regime} {c : Candidate}
    (h : GeometryOK b i z c) :
    (1 : ℝ) / 100000 < b.pay + (alphaQ b i z c.rate : ℝ) / 2 -
      endpointCost (bandPrefixCost b i z)
        ((1 - 79 / 100) / 3 - (alphaQ b i z c.rate : ℝ) - 2 * b.pay) (c.joint : ℝ) (1 / 149) := by
  have he := h.gap_le_endpoint
  dsimp only [GeometryOK] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hg⟩ := h
  have hg' : (target : ℝ) < (gapQ (payQ b) (alphaQ b i z c.rate) (prefixQ b i z) c.rootFinal : ℝ) := by
    exact_mod_cast hg
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hg'.trans_le he

/-- The real-input consequence of a row, conditional on the pointwise bill and
on the score variance. The mean and joint numerical bound are not hypotheses. -/
theorem RowOK.saving_of_scaled_score {I : Instance} (e : NearCell I) (hk : 149 ≤ opt I)
    {c : Candidate} (h : RowOK e.band e.index e.regime c)
    (hjoin : ∀ π : Order I,
      let a : ℝ := alphaQ e.band e.index e.regime c.rate
      let G := guardedCost (opt I : ℝ) e.band.pay (BFAbsolute.Prefix.clipped I e.band.pay π) (e.scaledScore a π)
      let U := volumeCost (opt I : ℝ) (e.suffixWeight π)
      (bins I π : ℝ) ≤ G + max (U - G) 0)
    (hvariance :
      let a := alphaQ e.band e.index e.regime c.rate
      permMean I (fun π => (e.scaledScore (a : ℝ) π - (a : ℝ) * (opt I : ℝ)) ^ 2) ≤
        (scoreVarianceQ (coreQ e.band e.index) (nQ e.band e.index) a : ℝ) * (opt I : ℝ)) :
    (1 : ℝ) / 100000 < 3 / 2 - ratio I := by
  let a : ℝ := alphaQ e.band e.index e.regime c.rate
  have hgeo := h.1
  dsimp only [GeometryOK] at hgeo
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, hE, _⟩ := hgeo
  have ha' : 0 ≤ a := by dsimp only [a]; exact_mod_cast ha.le
  have hZ := e.scaledScore_mean ha' (h.scoreMean e hk)
  have hs := e.saving_from_score_moments hk (e.scaledScore a) a _ _ hjoin hZ hvariance h.1.jointBound
  have he : 0 ≤ bandPrefixCost e.band e.index e.regime := by rw [← castPrefix]; exact_mod_cast hE
  have hv : 0 ≤ (c.joint : ℝ) := by rw [Candidate.joint, Rat.cast_pow]; positivity
  have hc := endpoint_to_scale he hv ((1 - 79 / 100) / 3 - a - 2 * e.band.pay) (by decide : 0 < 149) hk
  exact h.1.endpoint.trans_le ((sub_le_sub_left hc _).trans hs)

def a01_108_r3 : Candidate :=
  ⟨6916801 / 200000000, 383239526791 / scale, 27500796107 / 250000000000, 58965806987 / scale⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem replay_a01_108_r3 : RowOK .a01 108 .r3 a01_108_r3 := by
  constructor
  · decide +kernel
  · unfold WindowsOK
    decide +kernel

end BFAbsolute.Cert.CellArithmetic
