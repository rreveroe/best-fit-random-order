import BFAsymptotic.WarmClockSchedule
import BFAsymptotic.WarmFirstTrial

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmSlots WarmTrials
open scoped Classical

variable {A : Type*}

/-- Two actual seeds in the same deterministic calendar block. The first
seed's opening remains on the original clock; the second seed sees the
same singleton, with no intervening touch. -/
structure PairCompletion (I : Input A) (start : ℕ) (t : Clock I) where
  first : Clock I
  firstLabel : A
  secondLabel : A
  bin : ℕ
  seed : Box
  inBlock : start ≤ first.val
  ordered : first < t
  opened : SeedOpen I first firstLabel
  openedIndex : bin = (I.frame first.val).length
  preSeed : (I.frame t.val)[bin]? = some seed
  single : SingleSeed seed
  sameSize : seed.load = I.size firstLabel
  untouched : ∀ u : ℕ, first.val < u → u < t.val → I.dest u ≠ some bin
  smallSecond : SmallAt I t secondLabel
  landed : I.dest t = some bin

def BlockPair (I : Input A) (start : ℕ) (t : Clock I) : Prop := Nonempty (PairCompletion I start t)

theorem PairCompletion.pairBirth {I : Input A} {start : ℕ} {t : Clock I}
    (p : PairCompletion I start t) : PairBirth I t :=
  ⟨p.secondLabel,p.bin,p.seed,p.smallSecond,p.landed,p.preSeed,p.single⟩

/-- Every real new SS has a chronological pair record. At a particular
block boundary we keep it only when the first seed opened in that block. -/
theorem pairBirth_has_clock_record (I : Input A) (hl : I.Legal) {t : Clock I} (hp : PairBirth I t) :
    BlockPair I 0 t := by
  obtain ⟨a,j,z,ha,hj,hz,hs⟩ := hp
  obtain ⟨k,x,hkt,hopen,hidx,hx,hu⟩ := seed_origin I hl t.val j t.isLt.le z hz hs
  exact ⟨⟨k,x,a,j,z,Nat.zero_le _,hkt,hopen,hidx,hz,hs,hx,hu,ha,hj⟩⟩

/-- The real SS slot has exactly the room of these two seeds. When the
trial labels coincide with the seeds, its virtual room is this room. -/
theorem PairCompletion.birthRoom {I : Input A} {start : ℕ} {t : Clock I}
    (p : PairCompletion I start t) : (I.roomAtBirth t).room = 1-I.size p.firstLabel-I.size p.secondLabel := by
  have hl : land I.size (I.frame t.val) (.regular p.secondLabel) = some p.bin := by
    simpa only [Input.dest,p.smallSecond.1] using p.landed
  obtain ⟨z,hz,hput⟩ := regular_landing I.size (I.frame t.val) p.secondLabel p.bin hl
  have hafter : (I.frame (t.val+1))[p.bin]? = some z := by
    simpa only [Input.frame,p.smallSecond.1] using hz
  have he := hput _ p.preSeed
  change 1 - (((I.frame (t.val+1))[(I.dest t).getD 0]?).map Box.load).getD 0 = _
  rw [p.landed,Option.getD_some,hafter,Option.map_some,Option.getD_some,he]
  change 1-(p.seed.load+I.size p.secondLabel) = 1-I.size p.firstLabel-I.size p.secondLabel
  rw [p.sameSize]
  ring

theorem seedOpen_not_pairBirth {I : Input A} {t : Clock I} {a : A} (h : SeedOpen I t a) : ¬ PairBirth I t := by
  intro hp
  obtain ⟨_,j,_,_,hj,hpre,_⟩ := hp
  have he : I.dest t = some (I.frame t.val).length := by simp [Input.dest,h.1.1,land,h.2]
  have hj' : j = (I.frame t.val).length := Option.some.inj (hj.symm.trans he)
  have hlt := (List.getElem?_eq_some_iff.mp hpre).choose
  omega

def smallVisit (I : Input A) (t : Clock I) : Prop := ∃ a, SmallAt I t a

noncomputable def blockOutcome (I : Input A) (start : ℕ) (t : Clock I) : Outcome :=
  ⟨decide (∃ a, SeedOpen I t a),decide (BlockPair I start t)⟩

/-- The phase before the current tick uses only earlier resolved outcomes.
At a visit the selection flag uses this phase and the pre-fixed small mask,
not the size, label reservation, or placement of the current small item. -/
noncomputable def phaseBefore (I : Input A) (start : ℕ) : ℕ → Phase
  | 0 => .first
  | t+1 =>
    let q := phaseBefore I start t
    if h : start ≤ t ∧ t < I.n then
      let j : Clock I := ⟨t,h.2⟩
      if smallVisit I j then advance q (blockOutcome I start j) else q
    else q

def Ready (q : Phase) : Prop := q = .second ∨ q = .awaitPair

private theorem advance_ready (q : Phase) (x : Outcome)
    (h : Ready q) (hf : x.formed = false) : Ready (advance q x) := by
  rcases h with rfl | rfl <;> simp [Ready,advance,hf]

private theorem advance_open_ready (q : Phase) (x : Outcome)
    (ho : x.opened = true) (hf : x.formed = false) : Ready (advance q x) := by
  cases q <;> simp [Ready,advance,ho,hf]

theorem ready_after_open {I : Input A} {start : ℕ} {t : Clock I} {a : A}
    (ht : start ≤ t.val) (ho : SeedOpen I t a) : Ready (phaseBefore I start (t.val+1)) := by
  have hs : start ≤ t.val ∧ t.val < I.n := ⟨ht,t.isLt⟩
  have hv : smallVisit I t := ⟨a,ho.1⟩
  have hno : ¬ BlockPair I start t := fun ⟨p⟩ => seedOpen_not_pairBirth ho p.pairBirth
  simp only [phaseBefore,dif_pos hs]
  change Ready (if smallVisit I t then advance (phaseBefore I start t.val) (blockOutcome I start t) else phaseBefore I start t.val)
  rw [if_pos hv]
  apply advance_open_ready
  · simp [blockOutcome,show ∃ a, SeedOpen I t a from ⟨a,ho⟩]
  · simp [blockOutcome,hno]

private theorem ready_until_no_pair (I : Input A) (start lo hi : ℕ) (hhi : hi ≤ I.n) (hlo : lo ≤ hi)
    (hr : Ready (phaseBefore I start lo))
    (hquiet : ∀ u : Clock I, lo ≤ u.val → u.val < hi → ¬ BlockPair I start u) :
    Ready (phaseBefore I start hi) := by
  induction hi with
  | zero =>
    have he : lo = 0 := by omega
    rwa [he] at hr
  | succ hi ih =>
    by_cases he : lo = hi+1
    · rwa [he] at hr
    · have hk : lo ≤ hi := by omega
      have hready := ih (by omega) hk (fun u hu₁ hu₂ => hquiet u hu₁ (by omega))
      by_cases hp : start ≤ hi ∧ hi < I.n
      · let j : Clock I := ⟨hi,hp.2⟩
        have hno : ¬ BlockPair I start j := hquiet j hk (Nat.lt_succ_self _)
        simp only [phaseBefore,dif_pos hp]
        change Ready (if smallVisit I j then advance (phaseBefore I start hi) (blockOutcome I start j) else phaseBefore I start hi)
        by_cases hv : smallVisit I j
        · rw [if_pos hv]; exact advance_ready _ _ hready (by simp [blockOutcome,hno])
        · rwa [if_neg hv]
      · simpa only [phaseBefore,dif_neg hp] using hready

/-- A completed physical pair cannot reach the reset phase illegally:
there is no other SS birth between its seed's opening and its own finish. -/
theorem block_outcome_legal (I : Input A) (hl : I.Legal) (start : ℕ) (t : Clock I) :
    LegalAt (phaseBefore I start t.val) (blockOutcome I start t) := by
  intro h
  have hb : BlockPair I start t := by simpa only [blockOutcome,decide_eq_true_eq] using h
  obtain ⟨p⟩ := hb
  have hr := ready_after_open p.inBlock p.opened
  apply ready_until_no_pair I start (p.first.val+1) t.val t.isLt.le (Nat.succ_le_of_lt p.ordered) hr
  intro u hu₁ hu₂ hu
  obtain ⟨q⟩ := hu
  have he := pair_before_pending_seed I hl p.ordered p.opened p.openedIndex p.preSeed p.single p.untouched hu₂ q.pairBirth
  change u.val < p.first.val at he
  omega

/-- The list consists solely of actual visits in the block at which the
pre-arrival selector requested a trial. In particular it includes the
already recorded visits of any unfinished/cancelled epoch and contains no
padding coordinates. -/
noncomputable def trialClocks (I : Input A) (start stop : ℕ) : List (Clock I) :=
  (List.finRange I.n).filter fun t => decide (start ≤ t.val ∧ t.val < stop ∧
    smallVisit I t ∧ wants (phaseBefore I start t.val) = true)

theorem mem_trialClocks (I : Input A) (start stop : ℕ) (t : Clock I) :
    t ∈ trialClocks I start stop ↔ start ≤ t.val ∧ t.val < stop ∧
      smallVisit I t ∧ wants (phaseBefore I start t.val) = true := by
  simp [trialClocks]

/-- Extending the time limit does not revise which earlier trials were
recorded, whether the old limit ended a successful epoch or not. -/
theorem trial_record_persistent (I : Input A) (start stop later : ℕ) (h : stop ≤ later) (t : Clock I)
    (ht : t.val < stop) : t ∈ trialClocks I start later ↔ t ∈ trialClocks I start stop := by
  rw [mem_trialClocks,mem_trialClocks]
  simp only [ht,ht.trans_le h,true_and]

end BFAsymptotic.WarmClock
