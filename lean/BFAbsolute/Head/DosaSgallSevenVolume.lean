import BFAbsolute.Head.DosaSgallSmallBins
import BFShared.Ratio
import Mathlib.Tactic.Linarith

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- Sum of actual loads over all final bin indices is the input volume. -/
theorem sum_all_final_loads (I : Instance) (π : Order I) :
    (∑ b : Fin (bins I π), load (stateAfter I π I.n) b.val) = volume I := by
  let s := stateAfter I π I.n
  change (∑ b : Fin s.length, load s b.val) = _
  simp_rw [load_eq_get s]
  have hlist : List.ofFn (fun b : Fin s.length => s.get b) = s := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simp
  rw [← List.sum_ofFn, hlist]
  exact final_sum_eq_volume I π

private theorem sum_complement_final_loads (I : Instance) (π : Order I) (S : Finset (Fin (bins I π))) :
    (∑ b ∈ S, load (stateAfter I π I.n) b.val) +
      (∑ b ∈ Finset.univ \ S, load (stateAfter I π I.n) b.val) = volume I := by
  classical
  let L (b : Fin (bins I π)) := load (stateAfter I π I.n) b.val
  have hs := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset (Fin (bins I π))))
    (Finset.subset_univ S) (f := L)
  rw [add_comm] at hs
  exact hs.trans (sum_all_final_loads I π)

private theorem card_complement {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ \ S).card + S.card = n := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)

/-- Appendix E.4 volume part only. `S` is the collection of common or big
bins and `R` is a subset of regular bins. Instead of asserting any unproved
classification, the interface requires the stated class count and the
actual volume conclusion of 4.4(v) on subsets containing three regular bins.
Then a seven-bin violation has twelve BF bins, seven outside `S`, all of
those light, and no pair of final loads of sum at least `3/2`. -/
theorem seven_violation_volume_restrictions (I : Instance) (π : Order I)
    (hk : opt I = 7) (hB : 12 ≤ bins I π)
    (S R : Finset (Fin (bins I π))) (hRS : R ⊆ S)
    (hR : 5 ≤ R.card) (hHlo : 5 ≤ (Finset.univ \ S).card)
    (hHhi : (Finset.univ \ S).card ≤ 7)
    (hCommon : ∀ T : Finset (Fin (bins I π)), T ⊆ S → 3 ≤ (T ∩ R).card →
      (2 / 3 : ℝ) * T.card < ∑ b ∈ T, load (stateAfter I π I.n) b.val) :
    bins I π = 12 ∧ (Finset.univ \ S).card = 7 ∧
      (∀ b ∈ Finset.univ \ S, load (stateAfter I π I.n) b.val < 2 / 3) ∧
      ∀ b c : Fin (bins I π), b ≠ c →
        load (stateAfter I π I.n) b.val + load (stateAfter I π I.n) c.val < 3 / 2 := by
  classical
  let L (b : Fin (bins I π)) := load (stateAfter I π I.n) b.val
  have hv : volume I ≤ 7 := by simpa [hk] using volume_le_opt I
  have smallChoice {n : ℕ} (hn : n ≤ R.card) :
      ∃ T : Finset (Fin (bins I π)), T ⊆ R ∧ T.card = n := Finset.exists_subset_card_eq hn
  obtain ⟨A, hAR, hA⟩ := smallChoice hR
  have hAload : (10 / 3 : ℝ) < ∑ b ∈ A, L b := by
    have h := hCommon A (hAR.trans hRS) (by rw [Finset.inter_eq_left.mpr hAR, hA]; decide)
    norm_num [hA] at h
    exact h
  have hCount : bins I π = 12 := by
    by_contra h
    have hAc := card_complement A
    have hAc' : 8 ≤ (Finset.univ \ A).card := by omega
    have hAcLoad := sum_actual_load_gt_half_card I π (Finset.univ \ A) (by omega)
    have hAcReal : (8 : ℝ) ≤ ((Finset.univ \ A).card : ℝ) := by exact_mod_cast hAc'
    have hsum := sum_complement_final_loads I π A
    linarith only [hAload, hAcLoad, hAcReal, hsum, hv]
  have hH : (Finset.univ \ S).card = 7 := by
    by_contra h
    have hcard := card_complement S
    have hSc : 3 ≤ (S ∩ R).card := by
      rw [Finset.inter_eq_right.mpr hRS]
      omega
    have hSl := hCommon S (fun _ h => h) hSc
    have hHl := sum_actual_load_gt_half_card I π (Finset.univ \ S) (by omega)
    have hSum := sum_complement_final_loads I π S
    have hCardReal : (((Finset.univ \ S).card : ℕ) : ℝ) + (S.card : ℝ) = 12 := by
      exact_mod_cast (hcard.trans hCount)
    have hHreal : (((Finset.univ \ S).card : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show (Finset.univ \ S).card ≤ 6 by omega)
    linarith only [hSl, hHl, hSum, hCardReal, hHreal, hv]
  refine ⟨hCount, hH, ?_, ?_⟩
  · intro b hb
    by_contra! h
    have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
    have hbA : b ∉ A := fun hb' => hbS (hRS (hAR hb'))
    let T := insert b A
    have hT : T.card = 6 := by rw [show T = _ by rfl, Finset.card_insert_of_notMem hbA, hA]
    have hTc := card_complement T
    have hTc' : (Finset.univ \ T).card = 6 := by omega
    have hTl : (4 : ℝ) < ∑ a ∈ T, L a := by
      rw [show T = _ by rfl, Finset.sum_insert hbA]
      linarith only [hAload, h]
    have hTcl := sum_actual_load_gt_half_card I π (Finset.univ \ T) (by omega)
    rw [hTc'] at hTcl
    have hsum := sum_complement_final_loads I π T
    linarith only [hTl, hTcl, hsum, hv]
  · intro b c hbc
    by_contra! h
    let Q : Finset (Fin (bins I π)) := {b, c}
    have hQ : Q.card = 2 := by simp [Q, hbc]
    let A' := R \ Q
    have hA' : 3 ≤ A'.card := by
      have hp := Finset.card_le_card (show R ∩ Q ⊆ Q from Finset.inter_subset_right)
      have hn : A'.card + (R ∩ Q).card = R.card := by
        change (R \ Q).card + (R ∩ Q).card = R.card
        rw [← Finset.card_union_of_disjoint
          (show Disjoint (R \ Q) (R ∩ Q) from Finset.disjoint_left.mpr fun a ha hb =>
            (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2), Finset.sdiff_union_inter]
      omega
    obtain ⟨T, hTsub, hT⟩ := Finset.exists_subset_card_eq hA'
    have hTR : T ⊆ R := fun a ha => (Finset.mem_sdiff.mp (hTsub ha)).1
    have hTQ : Disjoint T Q := Finset.disjoint_left.mpr (fun a ha hq => (Finset.mem_sdiff.mp (hTsub ha)).2 hq)
    have hTl : (2 : ℝ) < ∑ a ∈ T, L a := by
      have h := hCommon T (hTR.trans hRS) (by rw [Finset.inter_eq_left.mpr hTR, hT])
      norm_num [hT] at h
      exact h
    let U := T ∪ Q
    have huu : U.card = 5 := by rw [show U = _ by rfl, Finset.card_union_of_disjoint hTQ, hT, hQ]
    have hUc := card_complement U
    have hUc' : (Finset.univ \ U).card = 7 := by omega
    have hUl : (7 / 2 : ℝ) < ∑ a ∈ U, L a := by
      rw [show U = _ by rfl, Finset.sum_union hTQ, show Q = _ by rfl, Finset.sum_pair hbc]
      linarith only [hTl, h]
    have hUcl := sum_actual_load_gt_half_card I π (Finset.univ \ U) (by omega)
    rw [hUc'] at hUcl
    have hsum := sum_complement_final_loads I π U
    linarith only [hUl, hUcl, hsum, hv]

end BFAbsolute.DosaSgall
