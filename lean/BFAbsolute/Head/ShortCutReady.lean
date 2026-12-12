import BFAbsolute.Head.ShortCut
import BFAbsolute.Head.FullCutProjection
import BFAbsolute.Head.FullCore

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

/-- The single-old residue enters the same empty waiting state as the E2
suffix, at the later of the cut and the first core receipt. -/
theorem third_short_start_ready (I : Instance) (π : Order I)
    (htop : (bins I π : ℝ) = totalPrice I (1 / 3) + 1) (hold : oldCount I π (1 / 3) = 1)
    (j : Fin I.n) (hj : 1 / 3 < I.size (π j)) (hj' : I.size (π j) ≤ 1 / 2) (hjold : destAt I π j = 0)
    (hfirst : ∀ i : Fin I.n, i < j → I.size (π i) ≤ 1 / 3)
    (huniq : ∀ i : Fin I.n, destAt I π i = 0 → 1 / 3 < I.size (π i) → i = j) :
    let s := max (cutTime I π (1 / 3)) (j.val + 1)
    ThirdSuffixReady I π s ∧ ¬ ∃ w, ThirdWaitingAt I π s w := by
  intro s
  obtain ⟨hnew, b, hb, a, ha, ha', hra, hub, hother⟩ :=
    one_old_suffix_saturated I π htop hold j hj hj' hjold huniq
  have hUnits (c : ℕ) (hc : c ∈ newIndices I π (1 / 3)) : binUnits I π (1 / 3) c I.n ≤ 2 := by
    rcases eq_or_ne c b with h | h
    · rw [h, hub]; omega
    · exact (hother c hc h).le
  have hl : j.val + 1 ≤ s := le_max_right _ _
  have hc : cutTime I π (1 / 3) ≤ s := le_max_left _ _
  have hn (i : Fin I.n) (hi : s ≤ i.val) (hcore : 1 / 3 < I.size (π i)) :
      oldCount I π (1 / 3) ≤ destAt I π i := by
    have hne : i ≠ j := by intro he; rw [he] at hi; omega
    exact (hnew i hne hcore).2
  refine ⟨⟨hc, hn, hUnits, fun i hi hlarge => saturated_new_large_opens I π hUnits i hlarge
    (hn i hi (by linarith only [hlarge]))⟩, ?_⟩
  apply third_waiting_empty_of_no_prior_new_core
  intro i hci his hcore
  have hi : i.val ≤ j.val := by change i.val < max _ _ at his; omega
  have he : i = j := le_antisymm hi (le_of_not_gt (fun h => (not_lt_of_ge (hfirst i h)) hcore))
  rw [he, hjold, hold]
  omega

/-- The exact waiting-suffix predicate used by the E8 counting step. -/
theorem third_short_noPairSuffix (I : Instance) (π : Order I) (A : FullThirdMatching I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (htop : (bins I π : ℝ) = totalPrice I (1 / 3) + 1) (hold : oldCount I π (1 / 3) = 1)
    (r : ℝ) (hr : 0 < r) (hpeak : maxPrefix I π (1 / 3) r ≤ r / 3) :
    ∃ j : Fin I.n, (1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2) ∧
      (∀ i : Fin I.n, i < j → I.size (π i) ≤ 1 / 3) ∧
      (∀ i : Fin I.n, i ≠ j → 1 / 3 < I.size (π i) → max (cutTime I π (1 / 3)) (j.val + 1) ≤ i.val) ∧
      (let s := max (cutTime I π (1 / 3)) (j.val + 1)
       NumericsFull.NoPairSuffix (opt I) none
         ((thirdCoreSegment I π (I.n - s) s
           (by have := cutTime_le I π (1 / 3); have := j.isLt; omega)).map (fun i => A.code (π i)))) := by
  have hp : 0 < totalPrice I (1 / 3) := by
    have hk : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
    linarith only [hfull, hk]
  obtain ⟨j, hj, hfirst⟩ := exists_first_core I π (1 / 3) hp
  obtain ⟨hd, hm, huniq⟩ := full_third_one_old_residue I π hfull htop.ge hold j hj hfirst r hr hpeak
  refine ⟨j, ⟨hj, hm⟩, hfirst, ?_, ?_⟩
  · intro i hne hi
    obtain ⟨hnew, _⟩ := one_old_suffix_saturated I π htop hold j hj hm hd huniq
    have ha := (hnew i hne hi).1
    have hb : j < i := lt_of_le_of_ne (le_of_not_gt (fun h => not_lt_of_ge (hfirst i h) hi)) hne.symm
    exact max_le ha hb
  · obtain ⟨hReady, hEmpty⟩ := third_short_start_ready I π htop hold j hj hm hd hfirst huniq
    dsimp only at hReady hEmpty ⊢
    refine third_noPairSuffix_segment hReady (opt I) (fun w => A.code (π w)) ?_ ?_ _ _ _ le_rfl none ?_
    · intro i hi; exact A.code_medium (π i) hi
    · intro w i hw hwm hi hrank; exact A.code_fit (π w) (π i) hw hwm hi hrank
    · intro w
      exact ⟨fun hw => (hEmpty ⟨w, hw⟩).elim, fun hw => (Option.not_mem_none w hw).elim⟩

end BFAbsolute.Head
