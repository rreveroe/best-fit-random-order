import BFAsymptotic.WarmActualBlockMean
import Mathlib.Data.Finset.Sort

namespace BFAsymptotic.WarmClock
open WarmTrials
open scoped Classical

noncomputable section
variable {A : Type*}

def recordedBefore (I : Input A) (start t : ℕ) : Finset (Clock I) :=
  Finset.univ.filter fun u => start ≤ u.val ∧ u.val < t ∧ smallVisit I u ∧ wants (phaseBefore I start u.val) = true

private theorem filter_clock_step (I : Input A) (P : Clock I → Prop) [DecidablePred P] (t : ℕ) (ht : t < I.n) :
    (Finset.univ.filter (fun u : Clock I => u.val < t+1 ∧ P u)).card =
      (Finset.univ.filter (fun u : Clock I => u.val < t ∧ P u)).card+(if P ⟨t,ht⟩ then 1 else 0) := by
  let a : Clock I := ⟨t,ht⟩
  let pre := Finset.univ.filter (fun u : Clock I => u.val < t ∧ P u)
  have hsub (u : Clock I) : u.val < t+1 ↔ u.val < t ∨ u = a := by
    constructor
    · intro hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Fin.ext hh)
    · rintro (hh | rfl)
      · omega
      · exact Nat.lt_succ_self _
  by_cases h : P a
  · have he : (Finset.univ.filter (fun u : Clock I => u.val < t+1 ∧ P u)) = insert a pre := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,pre,hsub]
      constructor
      · rintro ⟨hu,hp⟩
        exact hu.elim (fun ht => Or.inr ⟨ht,hp⟩) Or.inl
      · rintro (rfl | ⟨hu,hp⟩)
        · exact ⟨Or.inr rfl,h⟩
        · exact ⟨Or.inl hu,hp⟩
    rw [he,if_pos h,Finset.card_insert_of_notMem (by simp [pre,a])]
  · have he : (Finset.univ.filter (fun u : Clock I => u.val < t+1 ∧ P u)) = pre := by
      ext u
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,pre,hsub]
      constructor
      · rintro ⟨hu,hp⟩
        rcases hu with hu | rfl
        · exact ⟨hu,hp⟩
        · exact False.elim (h hp)
      · rintro ⟨hu,hp⟩
        exact ⟨Or.inl hu,hp⟩
    rw [he,if_neg h,Nat.add_zero]

private theorem recorded_step (I : Input A) (start t : ℕ) (ht : t < I.n) :
    (recordedBefore I start (t+1)).card = (recordedBefore I start t).card+
      (if start ≤ t ∧ smallVisit I ⟨t,ht⟩ ∧ wants (phaseBefore I start t) = true then 1 else 0) := by
  have he (k : ℕ) : recordedBefore I start k = Finset.univ.filter
      (fun u : Clock I => u.val < k ∧ (start ≤ u.val ∧ smallVisit I u ∧ wants (phaseBefore I start u.val) = true)) := by
    ext u
    simp only [recordedBefore,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [he,he]
  exact filter_clock_step I (fun u => start ≤ u.val ∧ smallVisit I u ∧ wants (phaseBefore I start u.val) = true) t ht

/-- On the original (including external) clock, every completed epoch
accounts for precisely two earlier recorded visits, plus the current
unfinished phase's credit. -/
theorem original_clock_trial_balance (I : Input A) (hl : I.Legal) (start t : ℕ) (ht : t ≤ I.n) :
    (recordedBefore I start t).card = 2*(blockCompletions I start t).card+credit (phaseBefore I start t) := by
  induction t with
  | zero => simp [recordedBefore,blockCompletions,phaseBefore,credit]
  | succ t ih =>
    have ht' := Nat.lt_of_succ_le ht
    let u : Clock I := ⟨t,ht'⟩
    have hrec : (recordedBefore I start (t+1)).card = (recordedBefore I start t).card+
        (if start ≤ t ∧ smallVisit I u ∧ wants (phaseBefore I start t) = true then 1 else 0) := recorded_step I start t ht'
    have hpair : (blockCompletions I start (t+1)).card = (blockCompletions I start t).card+
        (if BlockPair I start u then 1 else 0) := filter_clock_step I (BlockPair I start) t ht'
    have hb : BlockPair I start u → start ≤ t ∧ smallVisit I u := by
      rintro ⟨p⟩
      exact ⟨p.inBlock.trans p.ordered.le,p.secondLabel,p.smallSecond⟩
    have hprev := ih ht'.le
    by_cases hstart : start ≤ t
    · by_cases hvisit : smallVisit I u
      · simp only [hstart,hvisit,true_and] at hrec
        have hphase : phaseBefore I start (t+1) = advance (phaseBefore I start t) (blockOutcome I start u) := by
          simp only [phaseBefore,dif_pos (show start ≤ t ∧ t < I.n from ⟨hstart,ht'⟩),u,if_pos hvisit]
        let x : RunState := ⟨phaseBefore I start t,(recordedBefore I start t).card,(blockCompletions I start t).card⟩
        have hbal := tick_balance x (blockOutcome I start u) (block_outcome_legal I hl start u) hprev
        rw [hrec,hpair,hphase]
        simpa only [RunState.tick,x,blockOutcome,decide_eq_true_eq] using hbal
      · have hn : ¬ BlockPair I start u := fun hp => hvisit (hb hp).2
        simp only [hstart,hvisit,true_and,false_and,if_false,Nat.add_zero] at hrec
        simp only [if_neg hn,Nat.add_zero] at hpair
        have hp : phaseBefore I start (t+1) = phaseBefore I start t := by
          simp only [phaseBefore,dif_pos (show start ≤ t ∧ t < I.n from ⟨hstart,ht'⟩),u,if_neg hvisit]
        rwa [hrec,hpair,hp]
    · have hn : ¬ BlockPair I start u := fun hp => hstart (hb hp).1
      simp only [hstart,false_and,if_false,Nat.add_zero] at hrec
      simp only [if_neg hn,Nat.add_zero] at hpair
      have hp : phaseBefore I start (t+1) = phaseBefore I start t := by
        simp only [phaseBefore,dif_neg (fun h : start ≤ t ∧ t < I.n => hstart h.1)]
      rwa [hrec,hpair,hp]

private theorem earlier_count_eq {I : Input A} {start : ℕ} {t : Clock I} {p : PairCompletion I start t}
    (e : EpochTrials p) (r : ℕ) (hr : e.epoch ≤ r) (hrt : r ≤ t.val) :
    blockCompletions I start r = blockCompletions I start t.val := by
  ext u
  simp only [blockCompletions,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hu,hb⟩
    exact ⟨hu.trans_le hrt,hb⟩
  · rintro ⟨hu,hb⟩
    refine ⟨?_,hb⟩
    by_contra ht
    exact e.noEarlierPair u (hr.trans (Nat.le_of_not_gt ht)) hu hb

/-- Each completed epoch's two actual records occupy the consecutive
slots `2j, 2j+1` of the real, uncensored record, where j counts earlier
in-block completions. No padding coordinate has such a rank. -/
theorem EpochTrials.real_record_ranks {I : Input A} (hl : I.Legal) {start : ℕ} {t : Clock I}
    {p : PairCompletion I start t} (e : EpochTrials p) :
    (recordedBefore I start e.firstTrial.val).card = 2*(blockCompletions I start t.val).card ∧
    (recordedBefore I start e.secondTrial.val).card = 2*(blockCompletions I start t.val).card+1 := by
  have hfirst := e.firstEarliest p.first e.seedAt ⟨p.firstLabel,p.opened.1⟩
  have hsecond := e.secondEarliest t e.openerBeforePair ⟨p.secondLabel,p.smallSecond⟩
  have hF := original_clock_trial_balance I hl start e.firstTrial.val e.firstTrial.isLt.le
  have hS := original_clock_trial_balance I hl start e.secondTrial.val e.secondTrial.isLt.le
  rw [earlier_count_eq e _ e.firstAt (hfirst.trans p.ordered.le),first_trial_phase e,credit,Nat.add_zero] at hF
  rw [earlier_count_eq e _ (e.openerAt.trans e.openerBeforeSecond.le) hsecond,second_trial_phase e,credit] at hS
  exact ⟨hF,hS⟩

end
end BFAsymptotic.WarmClock
