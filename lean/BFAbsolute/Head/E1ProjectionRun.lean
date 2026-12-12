import BFAbsolute.Head.E1Projection
import BFAbsolute.Head.ShortCutProjection

namespace BFAbsolute.Head.E1Projection

open BFShared BFAbsolute.Cut

noncomputable section

variable {I : Instance} {π : Order I} {first : Fin I.n}

private theorem suffix_from (A : FullThirdMatching I) (h : ThirdE1Residue I π first)
    (len t : ℕ) (hlen : t + len ≤ I.n) (ht : thirdE1Start π first ≤ t)
    (seen : ℕ) (w : Option (Fin I.n)) (g : Option ℕ)
    (hm : MaskAt A π t seen) (hg : GuardAt A π t g)
    (hw : ∀ i, ThirdWaitingAt I π t i ↔ i ∈ w) :
    E1Count.suffix ⟨seen, w.map (fun i => A.code (π i)), g⟩
      ((thirdCoreSegment I π len t hlen).map (fun i => A.code (π i))) := by
  let R := h.suffix_ready
  induction len generalizing t seen w g with
  | zero => trivial
  | succ len ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    let code (i : Fin I.n) := A.code (π i)
    let s : E1Count.State := ⟨seen, w.map code, g⟩
    have hn : t + 1 + len ≤ I.n := by omega
    have ht' : thirdE1Start π first ≤ t + 1 := by omega
    let xs := thirdCoreSegment I π len (t + 1) hn
    have h0 := hm.nonzero h ht
    rw [thirdCoreSegment]
    change E1Count.suffix s ((if 1 / 3 < I.size (π j) then j :: xs else xs).map code)
    by_cases hc : 1 / 3 < I.size (π j)
    · rw [if_pos hc, List.map_cons, E1Count.suffix]
      have he := (A.code_medium _ hc)
      rw [h.sixRows] at he
      have hm' : MaskAt A π (t+1) (seen ||| (1 <<< code j)) := MaskAt.mark (j := j) hm hc
      by_cases hd : I.size (π j) ≤ 1 / 2
      · have hx : code j < 6 := he.2 hd
        refine ⟨?_, ?_⟩
        · simp only [E1Count.legal, if_pos hx]
          exact Or.inr (hg.medium_legal (j := j) h hc hd)
        have hg' : GuardAt A π (t+1) g := GuardAt.no_large (j := j) hg hd
        cases w with
        | none =>
          have hnone : ¬ ∃ i, ThirdWaitingAt I π j.val i := by
            rintro ⟨i, hi⟩
            exact Option.not_mem_none i ((hw i).1 hi)
          have hs := (third_medium_opens_when_empty R j ht ⟨hc, hd⟩ hnone).2
          have hw' (i : Fin I.n) : ThirdWaitingAt I π (t+1) i ↔ i ∈ some j := by
            rw [show t = j.val from rfl, hs, Option.mem_some]
            exact eq_comm
          simpa [E1Count.step, s, hx, h0] using
            ih (t+1) hn ht' _ (some j) g hm' hg' hw'
        | some u =>
          have hu : ThirdWaitingAt I π j.val u := (hw u).2 (Option.mem_some_self _)
          have hs := (third_medium_pairs_when_waiting R j ht ⟨hc, hd⟩ hu).2
          have hw' (i : Fin I.n) : ThirdWaitingAt I π (t+1) i ↔ i ∈ (none : Option (Fin I.n)) :=
            ⟨fun hi => (hs ⟨i, hi⟩).elim, fun hi => (Option.not_mem_none i hi).elim⟩
          simpa [E1Count.step, s, hx, h0] using
            ih (t+1) hn ht' _ none g hm' hg' hw'
      · have hl := lt_of_not_ge hd
        have hx : ¬ code j < 6 := fun hx => hd (he.1 hx)
        have hwait : (w.map code).elim True (code j-6 < ·) := by
          cases w with
          | none => trivial
          | some u =>
            have hu : ThirdWaitingAt I π j.val u := (hw u).2 (Option.mem_some_self _)
            simpa only [code, h.sixRows] using h.waiting_code_gt A hl hu
        refine ⟨?_, ?_⟩
        · simp only [E1Count.legal, if_neg hx]
          exact ⟨h0, hwait⟩
        let g' := if 3 ≤ E1Count.earlier s (code j-6) then
          some (g.elim (code j-6) (max (code j-6))) else g
        have hg' : GuardAt A π (t+1) g' := by
          simpa only [g', MaskAt.earlier_eq (s := s) hm, code, hl, true_and] using
            (GuardAt.next (j := j) hg)
        have hs := (third_large_waiting_step R j ht hl).2
        have hw' (i : Fin I.n) : ThirdWaitingAt I π (t+1) i ↔ i ∈ w := (hs i).trans (hw i)
        simpa only [show E1Count.step s (code j) = ⟨seen ||| (1 <<< code j), w.map code, g'⟩ by
          simp only [E1Count.step, if_neg hx, s, g']] using
            ih (t+1) hn ht' _ w g' hm' hg' hw'
    · rw [if_neg hc]
      have hs := third_waiting_preserved_by_dust j (R.cut_le.trans ht) (le_of_not_gt hc)
      have hw' (i : Fin I.n) : ThirdWaitingAt I π (t+1) i ↔ i ∈ w := (hs i).trans (hw i)
      have hg' : GuardAt A π (t+1) g := GuardAt.no_large (j := j) hg (by linarith only [le_of_not_gt hc])
      exact ih (t+1) hn ht' seen w g (MaskAt.dust (j := j) hm hc) hg' hw'

private def afterFirst (A : FullThirdMatching I) (π : Order I) (first : Fin I.n) : E1Count.State :=
  ⟨1 <<< A.code (π first), none, none⟩

private theorem after_first_step (A : FullThirdMatching I) (h : ThirdE1Residue I π first) :
    E1Count.legal E1Count.start (A.code (π first)) ∧
    E1Count.step E1Count.start (A.code (π first)) = afterFirst A π first := by
  have hm := (A.code_medium _ h.firstCore).2 h.firstMedium
  rw [h.sixRows] at hm
  simp [E1Count.legal, E1Count.step, E1Count.start, if_pos hm, afterFirst]

private theorem init_suffix (A : FullThirdMatching I) (h : ThirdE1Residue I π first)
    (len : ℕ) (hlen : thirdE1Start π first + len ≤ I.n) :
    E1Count.suffix (afterFirst A π first)
      ((thirdCoreSegment I π len (thirdE1Start π first) hlen).map (fun i => A.code (π i))) := by
  have hOnly (i : Fin I.n) (hi : i.val < thirdE1Start π first) (hc : 1 / 3 < I.size (π i)) : i = first := by
    by_contra he
    exact (not_lt_of_ge (h.core_after _ he hc)) hi
  have hm : MaskAt A π (thirdE1Start π first) (afterFirst A π first).seen := by
    intro x
    have hp : Past A π (thirdE1Start π first) x ↔ A.code (π first) = x := by
      constructor
      · rintro ⟨i, hi, hc, he⟩
        rwa [hOnly i hi hc] at he
      · exact fun he => ⟨first, (Nat.lt_succ_self _).trans_le (le_max_right _ _), h.firstCore, he⟩
    rw [hp]
    simp only [afterFirst, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  have hg : GuardAt A π (thirdE1Start π first) none := by
    intro l hl
    have he := hOnly l hl.1 (by linarith only [hl.2.1])
    exact (not_lt_of_ge h.firstMedium) (he ▸ hl.2.1)
  have hw (i : Fin I.n) : ThirdWaitingAt I π (thirdE1Start π first) i ↔ i ∈ (none : Option (Fin I.n)) :=
    ⟨fun hi => (h.waiting_empty ⟨i, hi⟩).elim, fun hi => (Option.not_mem_none i hi).elim⟩
  exact suffix_from A h len _ hlen le_rfl _ none none hm hg hw

/-- Before the suffix, every dust arrival leaves the projected state alone;
the single old-bin core consumes the first medium transition. -/
private theorem prefix_then_suffix (A : FullThirdMatching I) (h : ThirdE1Residue I π first)
    (len t : ℕ) (hlen : t + len ≤ I.n) (ht : t ≤ thirdE1Start π first)
    (hEnd : thirdE1Start π first ≤ t + len) :
    E1Count.suffix (if t ≤ first.val then E1Count.start else afterFirst A π first)
      ((thirdCoreSegment I π len t hlen).map (fun i => A.code (π i))) := by
  have hfs : first.val < thirdE1Start π first := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  induction len generalizing t with
  | zero => trivial
  | succ len ih =>
    by_cases he : t = thirdE1Start π first
    · subst t
      rw [if_neg (not_le_of_gt hfs)]
      exact init_suffix A h _ hlen
    have htl : t < thirdE1Start π first := lt_of_le_of_ne ht he
    let j : Fin I.n := ⟨t, by omega⟩
    have hn : t + 1 + len ≤ I.n := by omega
    have hsuf := ih (t+1) hn (by omega) (by omega)
    let xs := thirdCoreSegment I π len (t+1) hn
    rw [thirdCoreSegment]
    change E1Count.suffix _ ((if 1 / 3 < I.size (π j) then j :: xs else xs).map _)
    by_cases hc : 1 / 3 < I.size (π j)
    · have hj : j = first := by
        by_contra hh
        exact (not_lt_of_ge (h.core_after j hh hc)) htl
      have hf : t = first.val := congrArg Fin.val hj
      have hs := after_first_step A h
      rw [if_pos hc, if_pos hf.le, List.map_cons, E1Count.suffix, hj, hs.2]
      exact ⟨hs.1, by simpa only [if_neg (show ¬ t+1 ≤ first.val by omega)] using hsuf⟩
    · have hne : t ≠ first.val := by
        intro hf
        exact hc ((Fin.ext hf : j = first) ▸ h.firstCore)
      have hs : (if t ≤ first.val then E1Count.start else afterFirst A π first) =
          (if t+1 ≤ first.val then E1Count.start else afterFirst A π first) := by
        by_cases hh : t ≤ first.val
        · simp only [if_pos hh, if_pos (show t+1 ≤ first.val by omega)]
        · simp only [if_neg hh, if_neg (show ¬ t+1 ≤ first.val by omega)]
      rw [if_neg hc, hs]
      exact hsuf

-- The segment-to-word bridge is stated in terms of positions here because
-- the short-cut ordinary event hides the positions needed for protection.
private theorem core_segment_map (π : Order I) (len t : ℕ) (hlen : t + len ≤ I.n) :
    (thirdCoreSegment I π len t hlen).map π =
      (List.ofFn (fun j : Fin len => π ⟨t + j.val, by have := j.isLt; omega⟩)).filter
        (fun x => decide (1 / 3 < I.size x)) := by
  classical
  induction len generalizing t with
  | zero => simp [thirdCoreSegment]
  | succ len ih =>
    let i : Fin I.n := ⟨t, by omega⟩
    have hTail : (fun j : Fin len => π ⟨t + (j.succ : ℕ), by have := j.isLt; omega⟩) =
        fun j : Fin len => π ⟨(t + 1) + j.val, by have := j.isLt; omega⟩ := by
      funext j
      congr 1
      exact Fin.ext (by simp; omega)
    rw [thirdCoreSegment, List.ofFn_succ, hTail]
    simp only [List.filter_cons]
    by_cases hc : 1 / 3 < I.size (π i)
    · simp only [i, Fin.val_zero, Nat.add_zero, decide_eq_true_eq, if_pos hc, List.map_cons, ih]
    · simp only [i, Fin.val_zero, Nat.add_zero, decide_eq_true_eq, if_neg hc, ih]

/-- The actual one-old, low-peak residue implies the strengthened E1 event
on the complete projected labelled word, not on a cut-dependent subsample. -/
theorem residue_implies_e1 (A : FullThirdMatching I) (h : ThirdE1Residue I π first) :
    E1Count.E1 ((project I (thirdStock I) π).map A.code) := by
  have ht : thirdE1Start π first ≤ I.n := max_le (cutTime_le I π (1 / 3)) first.isLt
  have hwhole : (thirdCoreSegment I π I.n 0 (by simp)).map π = project I (thirdStock I) π := by
    rw [core_segment_map]
    simp only [project, word, mem_thirdStock, Nat.zero_add]
  rw [E1Count.E1, ← hwhole, List.map_map]
  simpa only [if_pos (Nat.zero_le first.val)] using
    prefix_then_suffix A h I.n 0 (by simp) (Nat.zero_le _) (by simpa using ht)

/-- Direct form with the frozen six-box, short low-peak hypothesis. -/
theorem third_short_six_projected_e1 (I : Instance) (π : Order I) (A : FullThirdMatching I)
    (hk : opt I = 6) (hfull : totalPrice I (1 / 3) = 9) (hB : bins I π = 10)
    (hold : oldCount I π (1 / 3) = 1) (hlo : maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3) :
    E1Count.E1 ((project I (thirdStock I) π).map A.code) := by
  obtain ⟨_, h⟩ := full_third_six_one_old_E1_residue I π hk hfull hB hold hlo
  exact residue_implies_e1 A h

end

end BFAbsolute.Head.E1Projection
