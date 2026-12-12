import BFAbsolute.Rank78.Base
import Mathlib.Order.Interval.Finset.Nat

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

/-- The shortfall of all bins except the actual destination, immediately
following a marked primary receipt. The definition also exists on every
other arrival; no distribution is conditioned on its being primary. -/
def cutTarget (I : Instance) (π : Order I) (j : Fin I.n) :
    Fin (stateAfter I π (j.val + 1)).length := ⟨destAt I π j, destAt_lt I π j⟩

def otherDeficit (I : Instance) (π : Order I) (j : Fin I.n) : ℝ :=
  let s := stateAfter I π (j.val + 1)
  ∑ b ∈ Finset.univ.erase (cutTarget I π j), max 0 (6 - 8 * s.get b)

/-- Deterministic interface between receipt accounting and the final gate.
Only the particular last unpaid primary is inspected. These are named proof
obligations, not a hypothesis of the desired public theorem. -/
structure CutBill (I : Instance) (π : Order I) (S : Finset (Label I)) : Prop where
  empty : cutTime I π S = 0 → (Z I π : ℝ) + 3 * S.card ≤ 3 - 3 * D I
  ordinary : ∀ j : Fin I.n, j.val + 1 = cutTime I π S → I.size (π j) ≤ 1 / 4 →
    (Z I π : ℝ) + 3 * S.card ≤ X I π (j.val + 1) + 3 * (arrivals I π S (j.val + 1)).card + 6
  marked : ∀ j : Fin I.n, j.val + 1 = cutTime I π S → π j ∈ S →
    (Z I π : ℝ) + 3 * S.card ≤
      X I π (j.val + 1) + 3 * (arrivals I π S (j.val + 1)).card + 5 + otherDeficit I π j

/-- Chosen on the fixed original order, possibly after observing all
candidates. Filtering positions and then using the order inverse makes the
same selection a set of item labels. -/
def retained (I : Instance) (π : Order I) (N : Finset (Label I)) (T : Fin I.n → ℝ) : Finset (Label I) :=
  N.filter fun a => T (π.symm a) + 3 * (arrivals I π N ((π.symm a).val + 1)).card < 4 - 3 * D I

theorem retained_subset (I : Instance) (π : Order I) (N : Finset (Label I)) (T : Fin I.n → ℝ) :
    retained I π N T ⊆ N := Finset.filter_subset _ _

theorem retained_gate {I : Instance} {π : Order I} {N : Finset (Label I)} {T : Fin I.n → ℝ}
    {j : Fin I.n} (h : π j ∈ retained I π N T) :
    T j + 3 * (arrivals I π N (j.val + 1)).card < 4 - 3 * D I := by
  simpa using (Finset.mem_filter.mp h).2

/-- First term of (J): the original-price peak, with empty prefix.
The late peak is kept distinct, since it includes a candidate count. -/
def earlyPeak (I : Instance) (π : Order I) : ℝ :=
  (Finset.range (I.n + 1)).sup' (by simp) (prefixScore I π)

def latePeak (I : Instance) (π : Order I) (N : Finset (Label I)) (start : ℕ) : ℝ :=
  (insert 0 ((Finset.Icc start I.n).image fun t =>
    prefixScore I π t + 3 * (arrivals I π N t).card)).sup' (by simp) id

theorem earlyPeak_bound (I : Instance) (π : Order I) {t : ℕ} (ht : t ≤ I.n) :
    prefixScore I π t ≤ earlyPeak I π :=
  Finset.le_sup' (f := prefixScore I π) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

theorem earlyPeak_nonneg (I : Instance) (π : Order I) : 0 ≤ earlyPeak I π := by
  simpa [prefixScore, positions] using earlyPeak_bound I π (Nat.zero_le I.n)

theorem latePeak_nonneg (I : Instance) (π : Order I) (N : Finset (Label I)) (start : ℕ) :
    0 ≤ latePeak I π N start :=
  Finset.le_sup' (f := id) (by simp)

theorem latePeak_bound (I : Instance) (π : Order I) (N : Finset (Label I)) {start t : ℕ}
    (ht : start ≤ t) (hn : t ≤ I.n) :
    prefixScore I π t + 3 * (arrivals I π N t).card ≤ latePeak I π N start := by
  unfold latePeak
  have hm : prefixScore I π t + 3 * (arrivals I π N t).card ∈
      (insert 0 ((Finset.Icc start I.n).image fun s => prefixScore I π s +
        3 * (arrivals I π N s).card)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨ht, hn⟩))
  exact Finset.le_sup' (f := id) hm

/-- The (J) logic. In the marked case the *single last cut* uses the strict
threshold, not a sum over possibly bad marked cuts. No probability model
occurs here. `hT` is only required at an actual primary marked receipt. -/
theorem gate_bound_of_bill (I : Instance) (π : Order I) (N : Finset (Label I)) (T : Fin I.n → ℝ)
    (start : ℕ) (hBill : CutBill I π (retained I π N T))
    (hEarly : ∀ t < start, arrivals I π N t = ∅)
    (hT : ∀ j : Fin I.n, π j ∈ N → preLoad I π j ≤ 1 / 2 →
      X I π (j.val + 1) + otherDeficit I π j ≤ T j) :
    (Z I π : ℝ) ≤ 6 - 3 * D I + earlyPeak I π + latePeak I π N start -
      3 * (retained I π N T).card := by
  let S := retained I π N T
  have hSN : S ⊆ N := retained_subset I π N T
  have hP := earlyPeak_nonneg I π
  have hH := latePeak_nonneg I π N start
  by_cases hc : cutTime I π S = 0
  · have he := hBill.empty hc
    linarith only [he, hP, hH]
  obtain ⟨j, hCut, hU, hLow⟩ := cutTime_witness I π S hc
  have hCount : ((arrivals I π S (j.val + 1)).card : ℝ) ≤ (arrivals I π N (j.val + 1)).card := by
    exact_mod_cast Finset.card_le_card (arrivals_subset π hSN (j.val + 1))
  rcases ordinary_or_marked_of_zero hU with hd | hm
  · have hb := hBill.ordinary j hCut hd
    rw [X] at hb
    by_cases he : j.val + 1 < start
    · have hp := earlyPeak_bound I π j.isLt
      rw [hEarly _ he, Finset.card_empty, Nat.cast_zero] at hCount
      linarith only [hb, hCount, hp, hH]
    · have hh := latePeak_bound I π N (le_of_not_gt he) j.isLt
      linarith only [hb, hCount, hh, hP]
  · have hb := hBill.marked j hCut hm
    have ht := hT j (hSN hm) hLow
    have hg := retained_gate hm
    have hs : (Z I π : ℝ) + 3 * S.card < 9 - 3 * D I := by
      linarith only [hb, ht, hg, hCount]
    have hh := strict_gate_round I π S.card hs
    linarith only [hh, hP, hH]

end

end BFAbsolute.Rank78
