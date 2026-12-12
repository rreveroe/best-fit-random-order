import BFAbsolute.Head.FullCutWaiting
import BFAbsolute.Head.NumericsFull

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

noncomputable section

/-- Filter to actual core arrivals in the clock interval `[t,t+len)`, without
changing their order or identifying labels of equal size. -/
def thirdCoreSegment (I : Instance) (π : Order I) : (len t : ℕ) → t + len ≤ I.n → List (Fin I.n)
  | 0, _, _ => []
  | len + 1, t, h =>
    let j : Fin I.n := ⟨t, by omega⟩
    let xs := thirdCoreSegment I π len (t + 1) (by omega)
    if 1 / 3 < I.size (π j) then j :: xs else xs

/-- The infinitary-size run and the historical ranked suffix test use the
same waiting state: a medium toggles it, dust is invisible, and each large
must reject the waiting medium. `hfit` is only the forward implication
from the rank comparison to physical compatibility. -/
theorem third_noPairSuffix_segment {I : Instance} {π : Order I} {start : ℕ}
    (h : ThirdSuffixReady I π start)
    (k : ℕ) (code : Fin I.n → ℕ)
    (htype : ∀ j, 1 / 3 < I.size (π j) → (code j < k ↔ I.size (π j) ≤ 1 / 2))
    (hfit : ∀ w j, 1 / 3 < I.size (π w) → I.size (π w) ≤ 1 / 2 →
      1 / 2 < I.size (π j) → code w ≤ code j - k → I.size (π w) + I.size (π j) ≤ 1)
    (len t : ℕ) (hlen : t + len ≤ I.n) (ht : start ≤ t)
    (w : Option (Fin I.n)) (hw : ∀ j, ThirdWaitingAt I π t j ↔ j ∈ w) :
    NumericsFull.NoPairSuffix k (w.map code) ((thirdCoreSegment I π len t hlen).map code) := by
  induction len generalizing t w with
  | zero => simp [thirdCoreSegment, NumericsFull.NoPairSuffix]
  | succ len ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    have hj : start ≤ j.val := ht
    have hn : t + 1 + len ≤ I.n := by omega
    have ht' : start ≤ t + 1 := by omega
    let xs := thirdCoreSegment I π len (t + 1) hn
    rw [thirdCoreSegment]
    change NumericsFull.NoPairSuffix k (w.map code)
      ((if 1 / 3 < I.size (π j) then j :: xs else xs).map code)
    by_cases hc : 1 / 3 < I.size (π j)
    · rw [if_pos hc, List.map_cons, NumericsFull.NoPairSuffix]
      by_cases hm : I.size (π j) ≤ 1 / 2
      · rw [if_pos ((htype j hc).2 hm)]
        cases w with
        | none =>
          have he : ¬ ∃ u, ThirdWaitingAt I π j.val u := by
            rintro ⟨u, hu⟩
            exact (Option.not_mem_none u) ((hw u).1 hu)
          have hs := (third_medium_opens_when_empty h j hj ⟨hc, hm⟩ he).2
          have hnext (u : Fin I.n) : ThirdWaitingAt I π (t + 1) u ↔ u ∈ some j := by
            change ThirdWaitingAt I π (j.val + 1) u ↔ u ∈ some j
            rw [hs u, Option.mem_some]
            exact eq_comm
          exact ih (t + 1) hn ht' (some j) hnext
        | some w =>
          have hwait : ThirdWaitingAt I π j.val w := (hw w).2 (Option.mem_some_self _)
          have he := (third_medium_pairs_when_waiting h j hj ⟨hc, hm⟩ hwait).2
          have hnext (u : Fin I.n) : ThirdWaitingAt I π (t + 1) u ↔ u ∈ (none : Option (Fin I.n)) :=
            ⟨fun hu => (he ⟨u, hu⟩).elim, fun hu => ((Option.not_mem_none u) hu).elim⟩
          exact ih (t + 1) hn ht' none hnext
      · have hl : 1 / 2 < I.size (π j) := lt_of_not_ge hm
        rw [if_neg (fun hlt => hm ((htype j hc).1 hlt))]
        obtain ⟨href, hs⟩ := third_large_waiting_step h j hj hl
        refine ⟨?_, ih (t + 1) hn ht' w (fun u => (hs u).trans (hw u))⟩
        intro a ha
        obtain ⟨u, hu, rfl⟩ := Option.mem_map.mp ha
        have huw := (hw u).2 hu
        exact lt_of_not_ge fun hle =>
          (not_le_of_gt (href u huw)) (hfit u j huw.2.2.1.1 huw.2.2.1.2 hl hle)
    · rw [if_neg hc]
      exact ih (t + 1) hn ht' w (fun u =>
        (third_waiting_preserved_by_dust j (h.cut_le.trans hj) (le_of_not_gt hc) u).trans (hw u))

/-- The complete projected E2 suffix starts with an empty waiting slot and
passes the historical `no_pair_suffix` condition. -/
theorem third_E2_noPairSuffix {I : Instance} {π : Order I} (h : ThirdE2Cut I π)
    (k : ℕ) (code : Fin I.n → ℕ)
    (htype : ∀ j, 1 / 3 < I.size (π j) → (code j < k ↔ I.size (π j) ≤ 1 / 2))
    (hfit : ∀ w j, 1 / 3 < I.size (π w) → I.size (π w) ≤ 1 / 2 →
      1 / 2 < I.size (π j) → code w ≤ code j - k → I.size (π w) + I.size (π j) ≤ 1) :
    let t := cutTime I π (1 / 3)
    NumericsFull.NoPairSuffix k none
      ((thirdCoreSegment I π (I.n - t) t (by have := cutTime_le I π (1 / 3); omega)).map code) := by
  dsimp only
  have ht := cutTime_le I π (1 / 3)
  apply third_noPairSuffix_segment h.suffix_ready k code htype hfit _ _ _ le_rfl none
  intro j
  exact ⟨fun hj => (third_waiting_empty_at_cut I π ⟨j, hj⟩).elim,
    fun hj => ((Option.not_mem_none j) hj).elim⟩

end

end BFAbsolute.Head
