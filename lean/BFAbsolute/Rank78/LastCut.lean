import BFAbsolute.Rank78.CutAccount
import BFAbsolute.Rank78.Suffix

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

theorem cut_bill_at (I : Instance) (π : Order I) {S : Finset (Label I)} (hS : MarkedSet I S)
    (j : Fin I.n) (hj : j.val + 1 = cutTime I π S) :
    let z := (stateAfter I π (j.val + 1)).get (cutTarget I π j)
    (Z I π : ℝ) + 3 * S.card ≤ X I π (j.val + 1) + 3 * (arrivals I π S (j.val + 1)).card +
      (6 - 8 * z + (if z ≤ 1 / 2 then 0 else 3)) + otherDeficit I π j := by
  let t := j.val + 1
  let s := stateAfter I π t
  let z := s.get (cutTarget I π j)
  have ht : t ≤ I.n := j.isLt
  have hcut (a : Fin I.n) (ha : t ≤ a.val) (hu : netUnits I S (π a) = 0) :
      1 / 2 < preLoad I π a := after_cut_paid_or_high I π S a (hj ▸ ha) hu
  have hOld : s.length ≤ bins I π := length_mono_between I π ht le_rfl
  have hSuffix₁ : 6 * ((bins I π : ℝ) - s.length) ≤ 3 * (suffixUnits I π S t : ℝ) + 3 := by
    have h : (2 : ℝ) * ((bins I π - s.length : ℕ) : ℝ) ≤ (suffixUnits I π S t : ℝ) + 1 := by
      exact_mod_cast suffix_bill I π S hS t ht hcut
    rw [Nat.cast_sub hOld] at h
    linarith only [h]
  have hSuffix₀ (hz : z ≤ 1 / 2) : 6 * ((bins I π : ℝ) - s.length) ≤ 3 * (suffixUnits I π S t : ℝ) := by
    have h : (2 : ℝ) * ((bins I π - s.length : ℕ) : ℝ) ≤ (suffixUnits I π S t : ℝ) := by
      exact_mod_cast suffix_bill_of_low I π S hS t ht hcut ⟨cutTarget I π j, hz⟩
    rw [Nat.cast_sub hOld] at h
    linarith only [h]
  have hbefore := old_bins_bound I π j
  change 6 * ((s.length : ℝ) - 1) ≤ 8 * (s.sum - z) + otherDeficit I π j at hbefore
  have he := split_score I π hS ht
  change 8 * s.sum + 3 * (suffixUnits I π S t : ℝ) + 3 * S.card - 9 * opt I = _ at he
  simp only [Z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  change _ ≤ X I π t + 3 * (arrivals I π S t).card +
    (6 - 8 * z + (if z ≤ 1 / 2 then 0 else 3)) + otherDeficit I π j
  by_cases hz : z ≤ 1 / 2
  · rw [if_pos hz]
    linarith only [he, hbefore, hSuffix₀ hz]
  · rw [if_neg hz]
    linarith only [he, hbefore, hSuffix₁]

theorem cut_bill_empty (I : Instance) (π : Order I) {S : Finset (Label I)} (hS : MarkedSet I S)
    (ht : cutTime I π S = 0) : (Z I π : ℝ) + 3 * S.card ≤ 3 - 3 * D I := by
  have hb := suffix_bill_empty I π S hS (fun j hu => after_cut_paid_or_high I π S j (by rw [ht]; omega) hu)
  have hp := prefix_suffix_units I π hS 0
  simp only [positions, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add,
    arrivals, Finset.filter_empty, Finset.card_empty, add_zero] at hp
  have hh : suffixUnits I π S 0 = ∑ j : Fin I.n, netUnits I S (π j) := by simp [suffixUnits]
  rw [← hh] at hb
  have ho := sum_units_add_D I
  have hc : (2 * bins I π + S.card + D I : ℕ) ≤ 3 * opt I + 1 := by omega
  have hf : 2 * (bins I π : ℝ) + S.card + D I ≤ 3 * (opt I : ℝ) + 1 := by exact_mod_cast hc
  simp only [Z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  linarith only [hf]

/-- The one last cut on the original BF path pays the available suffix price
for every marked subset, including subsets selected after seeing the path. -/
theorem cutBill (I : Instance) (π : Order I) {S : Finset (Label I)} (hS : MarkedSet I S) : CutBill I π S := by
  refine ⟨cut_bill_empty I π hS, ?_, ?_⟩
  · intro j hj hd
    have hne : cutTime I π S ≠ 0 := by omega
    obtain ⟨a, ha, _, hl⟩ := cutTime_witness I π S hne
    have he : a = j := Fin.ext (by omega)
    subst a
    have h := cut_bill_at I π hS j hj
    dsimp only at h
    rw [otherDeficit_zero_of_ordinary I π j hl hd] at h
    have hpos := (I.size_pos (π j)).le.trans (target_load_ge_size I π j)
    split_ifs at h with hlow
    · linarith only [h, hpos]
    · have hh := lt_of_not_ge hlow
      linarith only [h, hh]
  · intro j hj hm
    have h := cut_bill_at I π hS j hj
    dsimp only at h
    have hsize := (hS (π j) hm).1.trans_le (target_load_ge_size I π j)
    split_ifs at h with hlow
    · linarith only [h, hsize]
    · have hh := lt_of_not_ge hlow
      linarith only [h, hh]

/-- Equation (J), without an assumed cut bill. Only the prospective fee
bound (at marked primaries) and the deterministic start constraint remain. -/
theorem gate_bound (I : Instance) (π : Order I) (N : Finset (Label I)) (T : Fin I.n → ℝ)
    (start : ℕ) (hN : MarkedSet I N) (hEarly : ∀ t < start, arrivals I π N t = ∅)
    (hT : ∀ j : Fin I.n, π j ∈ N → preLoad I π j ≤ 1 / 2 →
      X I π (j.val + 1) + otherDeficit I π j ≤ T j) :
    (Z I π : ℝ) ≤ 6 - 3 * D I + earlyPeak I π + latePeak I π N start -
      3 * (retained I π N T).card :=
  gate_bound_of_bill I π N T start (cutBill I π (fun a ha => hN a (retained_subset I π N T ha))) hEarly hT

end

end BFAbsolute.Rank78
