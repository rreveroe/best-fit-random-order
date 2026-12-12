import BFAbsolute.Tail.SuffixMean

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cert

noncomputable section

private theorem weight_eq_iidMass {A : Type*} (count : A → ℕ) (n : ℕ) (q : A → ℝ)
    (h : ∀ a, (count a : ℝ) / n = q a) (m : ℕ) (w : Fin m → A) :
    wordWeight count n m w = iidMass q w := by
  induction m with
  | zero => simp [wordWeight, iidMass]
  | succ m ih =>
    rw [wordWeight, h, ih]
    simp only [iidMass, Fin.prod_univ_succ, Fin.tail]

namespace NearCell

variable {I : Instance} (e : NearCell I)

def upperWindowMass (count : Fin 6 → ℕ) (den scale m : ℕ) : ℕ :=
  transformUp count den scale (tableStep e.regime) m WaitingBits.empty

def checkedWindowNumerator (count : Fin 6 → ℕ) (den scale m : ℕ) : ℝ :=
  (negLogLower scale (scale - e.upperWindowMass count den scale m) 13 : ℝ) / scale -
    entropyDebit (nLower149 e.band e.index) m

/-- One real window uses the directed integer calculation on the independently
thinned word. The role-mass equality is a side condition, not an oracle. -/
theorem checkedWindowRatio_le (hk : 149 ≤ opt I) (count : Fin 6 → ℕ) (den scale m : ℕ)
    (hn : 0 < den) (hs : 0 < scale)
    (hRole : ∀ j, (count j : ℝ) / den = thinnedProbability e.band e.index j)
    (hu : 0 < e.upperWindowMass count den scale m) (hu' : e.upperWindowMass count den scale m ≤ scale)
    (hnum : 0 ≤ e.checkedWindowNumerator count den scale m) :
    e.checkedWindowNumerator count den scale m / (tiltUpper * (m : ℝ)) ≤ e.windowMeanLower m / (m : ℝ) := by
  let q := thinnedProbability e.band e.index
  let F := fun w : Fin m → Fin 6 => hitCount (tableStep e.regime) m w WaitingBits.empty
  have hp : 0 < e.windowTiltMass m := tiltMoment_pos (iidMass q) (5 / 6) F (iidMass_isLaw q (e.thinned_isLaw hk) m) (by norm_num)
  have he : e.windowTiltMass m ≤ (e.upperWindowMass count den scale m : ℝ) / scale := by
    have h := word_transform_le_rounded count den scale hn hs (tableStep e.regime) WaitingBits.empty m
    simpa only [weight_eq_iidMass count den q hRole m, windowTiltMass, tiltMoment, q, upperWindowMass] using h
  exact checked_rate_le scale (e.upperWindowMass count den scale m) m (e.windowTiltMass m)
    (entropyDebit (nLower149 e.band e.index) m) (e.windowMeanLower m) hs hu hu' hp he hnum le_rfl

/-- Checked rate comparisons imply the mean bound for the full suffix of this
real input. This does not perform any of those comparisons. -/
theorem score_mean_of_checked_rate (hk : 149 ≤ opt I) (count : Fin 6 → ℕ) (den scale : ℕ)
    (hn : 0 < den) (hs : 0 < scale) (rate : ℝ) (hr : 0 ≤ rate)
    (hRole : ∀ j, (count j : ℝ) / den = thinnedProbability e.band e.index j)
    (hCheck : ∀ m, minWindowWidth e.suffixLength149 ≤ m → m ≤ 42 →
      0 < e.upperWindowMass count den scale m ∧ e.upperWindowMass count den scale m ≤ scale ∧
      0 ≤ e.checkedWindowNumerator count den scale m ∧
      rate ≤ e.checkedWindowNumerator count den scale m / (tiltUpper * (m : ℝ))) :
    (suffixFraction e.band e.index e.regime - 1 / 149) * rate * (opt I : ℝ) ≤
      permMean I (fun π => (e.suffixScore π : ℝ)) := by
  apply e.score_mean hk rate hr
  intro m hlo hhi
  obtain ⟨hU, hUs, hnum, hrate⟩ := hCheck m hlo hhi
  have hm : (0 : ℝ) < m := by exact_mod_cast e.minWindowWidth_pos.trans_le hlo
  have hf := hrate.trans (e.checkedWindowRatio_le hk count den scale m hn hs hRole hU hUs hnum)
  have hb := (le_div_iff₀ hm).mp hf
  linarith only [hb, mul_comm rate (m : ℝ)]

end NearCell

end

end BFAbsolute.Tail
