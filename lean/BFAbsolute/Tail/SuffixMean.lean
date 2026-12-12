import BFAbsolute.Tail.WindowScores

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cert BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

namespace NearCell

variable {I : Instance} (e : NearCell I)

private def blockEmbedding (lo m : ℕ) (h : lo + m ≤ (coreLabels I).card) : Fin m ↪ Core (I := I) :=
  (Fin.natAddEmb lo).trans ((Fin.castLEEmb h).trans (coreLabels I).equivFin.symm.toEmbedding)

/-- The size and role clocks are aligned to the original core order. Outside
its finite domain we use zero size / the empty mask, which no score reads. -/
def coreSizeAt (ρ : Equiv.Perm (Core (I := I))) (j : ℕ) : ℝ :=
  if h : j < (coreLabels I).card then I.size (ρ ((coreLabels I).equivFin.symm ⟨j, h⟩)).val else 0

def coreRoleAt (ρ : Equiv.Perm (Core (I := I))) (j : ℕ) : Fin 6 :=
  if h : j < (coreLabels I).card then e.coreRole (ρ ((coreLabels I).equivFin.symm ⟨j, h⟩)) else 5

def slotFlags (ρ : Equiv.Perm (Core (I := I))) (j : ℕ) : CoreFlags := sizeFlags e.stock.m e.stock.u (coreSizeAt ρ j)

def suffixScore (π : Order I) : ℕ :=
  blockScore (waitingEligible (e.slotFlags (projectOrder I (coreLabels I) π)))
    ((coreLabels I).card - e.suffixLength) e.suffixLength

def windowTiltMass (m : ℕ) : ℝ :=
  tiltMoment (iidMass (thinnedProbability e.band e.index)) (5 / 6)
    (fun w : Fin m → Fin 6 => hitCount (tableStep e.regime) m w WaitingBits.empty)

def windowMeanLower (m : ℕ) : ℝ :=
  (-Real.log (e.windowTiltMass m) - entropyDebit (nLower149 e.band e.index) m) / (-Real.log (5 / 6))

private theorem table_window_le_actual (ρ : Equiv.Perm (Core (I := I))) (lo m : ℕ) (h : lo + m ≤ (coreLabels I).card) :
    hitCount (tableStep e.regime) m (deckWord (blockEmbedding lo m h) e.coreRole ρ) WaitingBits.empty ≤
      blockScore (waitingEligible (e.slotFlags ρ)) lo m := by
  let w := e.coreRoleAt ρ
  have hw : deckWord (blockEmbedding lo m h) e.coreRole ρ = fun i : Fin m => w (lo + i.val) := by
    funext i
    have hi : lo + i.val < (coreLabels I).card := by have := i.isLt; omega
    simp only [deckWord, w, coreRoleAt, dif_pos hi]
    rfl
  rw [hw, table_hits_eq_scan, scanBits_eq_scanWaiting, WaitingBits.view_empty]
  simp only [roleBits_view]
  have he := wait_and_reset_score (fun i => roleFlags e.regime (roleEquiv (w i))) lo (lo + m)
  simp only [Nat.add_sub_cancel_left] at he
  rw [he]
  have hs (i : ℕ) : (roleFlags e.regime (roleEquiv (w i))).subflags (e.slotFlags ρ i) := by
    by_cases hi : i < (coreLabels I).card
    · let j := ρ ((coreLabels I).equivFin.symm ⟨i, hi⟩)
      simp only [w, coreRoleAt, dif_pos hi, coreRole, slotFlags, coreSizeAt, Equiv.apply_symm_apply]
      exact roleFlags_sound _ _ _ _ _ e.threshold_ok (e.stock.roleOf_cap j.val)
    · simp only [w, coreRoleAt, dif_neg hi, show roleEquiv (5 : Fin 6) = .neutral from rfl,
        roleFlags, CoreFlags.subflags, false_implies, and_self]
  have hineq := waiting_score_mono hs (lo + m) lo
  simpa only [Nat.add_sub_cancel_left, blockScore] using hineq

theorem windowMeanLower_le_actual (hk : 149 ≤ opt I) {lo m : ℕ}
    (hm : m ≤ 42) (hm₀ : 0 < m) (h : lo + m ≤ (coreLabels I).card) :
    e.windowMeanLower m ≤ 𝔼 ρ : Equiv.Perm (Core (I := I)), (blockScore (waitingEligible (e.slotFlags ρ)) lo m : ℝ) := by
  have hr : e.windowMeanLower m ≤ 𝔼 ρ : Equiv.Perm (Core (I := I)),
      (hitCount (tableStep e.regime) m (deckWord (blockEmbedding lo m h) e.coreRole ρ) WaitingBits.empty : ℝ) :=
    e.cell_window_mean (blockEmbedding lo m h) hk hm hm₀
  refine hr.trans (Finset.expect_le_expect fun ρ _ => ?_)
  change (hitCount (tableStep e.regime) m (deckWord (blockEmbedding lo m h) e.coreRole ρ) WaitingBits.empty : ℝ) ≤ _
  exact_mod_cast e.table_window_le_actual ρ lo m h

/-- ABS-T-MEAN: combine checked per-window rates for the frozen width range.
The numerical certificate must still furnish `hRate`; no table computation
or independence across different windows is assumed in this implication. -/
theorem score_mean (hk : 149 ≤ opt I) (rate : ℝ) (hr₀ : 0 ≤ rate)
    (hRate : ∀ m : ℕ, minWindowWidth e.suffixLength149 ≤ m → m ≤ 42 → (m : ℝ) * rate ≤ e.windowMeanLower m) :
    (suffixFraction e.band e.index e.regime - 1 / 149) * rate * (opt I : ℝ) ≤
      permMean I (fun π => (e.suffixScore π : ℝ)) := by
  let lo := (coreLabels I).card - e.suffixLength
  let ms := windowWidths e.suffixLength
  have hs : 0 < e.suffixLength := by have := e.suffixLength149_ge; have := e.suffixLength149_le hk; omega
  have hsum : ms.sum = e.suffixLength := windowWidths_sum _ hs
  have hlast : lo + e.suffixLength = (coreLabels I).card := Nat.sub_add_cancel e.suffixLength_le
  have hh (m : ℕ) (hm : m ∈ ms) (j : ℕ) (_hj : lo ≤ j) (hj' : j + m ≤ lo + ms.sum) :
      (m : ℝ) * rate ≤ 𝔼 ρ : Equiv.Perm (Core (I := I)), (blockScore (waitingEligible (e.slotFlags ρ)) j m : ℝ) := by
    have h₁ := windowWidths_bounds e.suffixLength149 e.suffixLength (e.suffixLength149_le hk) hs m hm
    rw [hsum, hlast] at hj'
    exact (hRate m h₁.1 h₁.2).trans (e.windowMeanLower_le_actual hk h₁.2 (e.minWindowWidth_pos.trans_le h₁.1) hj')
  have hmean := mean_windows_le_block (fun ρ : Equiv.Perm (Core (I := I)) => waitingEligible (e.slotFlags ρ)) rate lo ms hh
  rw [hsum] at hmean
  change _ ≤ permMean I (fun π => (blockScore (waitingEligible (e.slotFlags (projectOrder I (coreLabels I) π))) lo e.suffixLength : ℝ))
  rw [projectOrder_expect I (coreLabels I) (fun ρ => (blockScore (waitingEligible (e.slotFlags ρ)) lo e.suffixLength : ℝ))]
  have hf := Nat.lt_floor_add_one (suffixFraction e.band e.index e.regime * (opt I : ℝ))
  change (suffixFraction e.band e.index e.regime) * (opt I : ℝ) < (e.suffixLength : ℝ) + 1 at hf
  have hr : (149 : ℝ) ≤ (opt I : ℝ) := by exact_mod_cast hk
  have hsize : (suffixFraction e.band e.index e.regime - 1 / 149) * (opt I : ℝ) ≤ (e.suffixLength : ℝ) := by
    nlinarith only [hf, hr]
  have hmul := mul_le_mul_of_nonneg_right hsize hr₀
  rw [mul_right_comm] 
  exact hmul.trans hmean

end NearCell

end

end BFAbsolute.Tail
