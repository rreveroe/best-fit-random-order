import BFAsymptotic.WarmTrialPollution

namespace BFAsymptotic.WarmClock
open WarmTrials
open scoped Classical

variable {A : Type*}

private theorem exists_first {I : Input A} (P : Clock I → Prop) (h : ∃ u, P u) :
    ∃ u, P u ∧ ∀ v, P v → u ≤ v := by
  let s := Finset.univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨u,hu⟩ := h
    exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩
  exact ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2,
    fun v hv => s.min'_le v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)⟩

private theorem actual_epoch_start {I : Input A} (hl : I.Legal) {start : ℕ} {t : Clock I}
    (p : PairCompletion I start t) :
    ∃ e : ℕ, (e = start ∨ ∃ q : Clock I, e = q.val+1 ∧ BlockPair I start q) ∧
      start ≤ e ∧ e ≤ p.first.val ∧ (∀ u : Clock I, e ≤ u.val → u < t → ¬ BlockPair I start u) := by
  let s := Finset.univ.filter (fun u : Clock I => u < t ∧ BlockPair I start u)
  by_cases h : s.Nonempty
  · let q := s.max' h
    obtain ⟨hqt,hq⟩ := (Finset.mem_filter.mp (s.max'_mem h)).2
    obtain ⟨qpair⟩ := hq
    have he := pair_before_pending_seed I hl p.ordered p.opened p.openedIndex p.preSeed
      p.single p.untouched hqt qpair.pairBirth
    refine ⟨q.val+1,Or.inr ⟨q,rfl,⟨qpair⟩⟩,?_,Nat.succ_le_of_lt he,?_⟩
    · exact qpair.inBlock.trans ((show qpair.first.val ≤ q.val from qpair.ordered.le).trans (Nat.le_succ _))
    · intro u hu₁ hu₂ hu
      have hv : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu₂,hu⟩
      have hle : u.val ≤ q.val := s.le_max' u hv
      omega
  · refine ⟨start,Or.inl rfl,le_rfl,p.inBlock,fun u _ hut hu => ?_⟩
    exact h ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hut,hu⟩⟩

/-- Three minima on the original clock determine the two recorded trials
and the first opener. These exist for every actual in-block completion.
The minima are from history order, not from finding a successful pair. -/
theorem actual_epoch_trials {I : Input A} (hl : I.Legal) {start : ℕ} {t : Clock I}
    (p : PairCompletion I start t) : Nonempty (EpochTrials p) := by
  obtain ⟨e,hprev,he,hseed,hquiet⟩ := actual_epoch_start hl p
  obtain ⟨f,⟨hf₁,hf₂⟩,hfmin⟩ := exists_first (fun u => e ≤ u.val ∧ smallVisit I u)
    ⟨p.first,hseed,p.firstLabel,p.opened.1⟩
  obtain ⟨o,⟨ho₁,ho₂⟩,homin⟩ := exists_first (fun u => e ≤ u.val ∧ ∃ a, SeedOpen I u a)
    ⟨p.first,hseed,p.firstLabel,p.opened⟩
  have hot : o < t := (homin _ ⟨hseed,p.firstLabel,p.opened⟩).trans_lt p.ordered
  obtain ⟨d,⟨hd₁,hd₂⟩,hdmin⟩ := exists_first (fun u => o < u ∧ smallVisit I u)
    ⟨t,hot,p.secondLabel,p.smallSecond⟩
  exact ⟨{
    epoch := e
    firstTrial := f
    opener := o
    secondTrial := d
    prev := hprev
    epochInBlock := he
    firstAt := hf₁
    openerAt := ho₁
    seedAt := hseed
    openerBeforeSecond := hd₁
    openerBeforePair := hot
    hfirst := hf₂
    hsecond := hd₂
    hopen := ho₂
    firstEarliest := fun u hu hs => hfmin u ⟨hu,hs⟩
    openEarliest := fun u hu hs => homin u ⟨hu,hs⟩
    secondEarliest := fun u hu hs => hdmin u ⟨hu,hs⟩
    noEarlierPair := hquiet }⟩

/-- An interval with no small visit does not read new trial data or advance
its stage. This is the only way to skip calendar ticks in the extraction. -/
private theorem phase_eq_no_small (I : Input A) (start lo hi : ℕ) (hle : lo ≤ hi)
    (h : ∀ u : Clock I, lo ≤ u.val → u.val < hi → ¬ smallVisit I u) :
    phaseBefore I start hi = phaseBefore I start lo := by
  induction hi with
  | zero =>
    have he : lo = 0 := by omega
    rw [he]
  | succ hi ih =>
    by_cases he : lo = hi+1
    · rw [he]
    · have h₁ : lo ≤ hi := by omega
      have hi' := ih h₁ (fun u hu hv => h u hu (by omega))
      by_cases hp : start ≤ hi ∧ hi < I.n
      · have hn := h ⟨hi,hp.2⟩ h₁ (Nat.lt_succ_self _)
        simpa only [phaseBefore,dif_pos hp,if_neg hn] using hi'
      · simpa only [phaseBefore,dif_neg hp] using hi'

private theorem phase_at_start (I : Input A) (start t : ℕ) (h : t ≤ start) :
    phaseBefore I start t = .first := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : ¬ (start ≤ t ∧ t < I.n) := fun h' => by omega
    simpa only [phaseBefore,dif_neg hn] using ih (by omega)

private theorem phase_after_block_pair {I : Input A} {start : ℕ} {t : Clock I} (p : PairCompletion I start t) :
    phaseBefore I start (t.val+1) = .first := by
  have he : start ≤ t.val ∧ t.val < I.n := ⟨p.inBlock.trans p.ordered.le,t.isLt⟩
  have hvisit : smallVisit I t := ⟨p.secondLabel,p.smallSecond⟩
  have hp : BlockPair I start t := ⟨p⟩
  simp only [phaseBefore,dif_pos he]
  change (if smallVisit I t then advance (phaseBefore I start t.val) (blockOutcome I start t) else _) = .first
  simp [hvisit,advance,blockOutcome,hp]

theorem first_trial_phase {I : Input A} {start : ℕ} {t : Clock I} {p : PairCompletion I start t}
    (e : EpochTrials p) : phaseBefore I start e.firstTrial.val = .first := by
  rw [phase_eq_no_small I start e.epoch e.firstTrial.val e.firstAt]
  · rcases e.prev with h | ⟨u,h,⟨q⟩⟩
    · rw [h]
      exact phase_at_start I start start le_rfl
    · rw [h]
      exact phase_after_block_pair q
  · intro u hu hv hsmall
    exact (not_le_of_gt hv) (e.firstEarliest u hu hsmall)

private theorem not_ready_until_first_open {I : Input A} {start : ℕ} {t : Clock I} {p : PairCompletion I start t}
    (e : EpochTrials p) (r : ℕ) (hr : e.firstTrial.val ≤ r ∧ r ≤ e.opener.val) :
    phaseBefore I start r = .first ∨ phaseBefore I start r = .awaitOpening := by
  induction r with
  | zero => exact Or.inl rfl
  | succ r ih =>
    by_cases he : e.firstTrial.val = r+1
    · exact Or.inl (he ▸ first_trial_phase e)
    · have hr₁ : e.firstTrial.val ≤ r := by omega
      have hr₂ : r < e.opener.val := by omega
      have hr₃ : r < I.n := hr₂.trans e.opener.isLt
      have hstart : start ≤ r := e.epochInBlock.trans (e.firstAt.trans hr₁)
      have hp : start ≤ r ∧ r < I.n := ⟨hstart,hr₃⟩
      let u : Clock I := ⟨r,hr₃⟩
      have hro : u < e.opener := hr₂
      have hpair : ¬ BlockPair I start u := e.noEarlierPair u (e.firstAt.trans hr₁) (hro.trans e.openerBeforePair)
      have hopen : ¬ ∃ a, SeedOpen I u a := fun h => (not_le_of_gt hro) (e.openEarliest u (e.firstAt.trans hr₁) h)
      have hpre := ih ⟨hr₁,hr₂.le⟩
      have hEq : phaseBefore I start (r+1) =
          if smallVisit I u then advance (phaseBefore I start r) (blockOutcome I start u) else phaseBefore I start r := by
        simp only [phaseBefore,dif_pos hp,u]
      rw [hEq]
      by_cases hvisit : smallVisit I u
      · rw [if_pos hvisit]
        rcases hpre with heq | heq <;> simp [advance,blockOutcome,hpair,hopen,heq]
      · rwa [if_neg hvisit]

theorem second_trial_phase {I : Input A} {start : ℕ} {t : Clock I} {p : PairCompletion I start t}
    (e : EpochTrials p) : phaseBefore I start e.secondTrial.val = .second := by
  have hb := Nat.succ_le_of_lt (show e.opener.val < e.secondTrial.val from e.openerBeforeSecond)
  rw [phase_eq_no_small I start (e.opener.val+1) e.secondTrial.val hb]
  · have hop : start ≤ e.opener.val ∧ e.opener.val < I.n := ⟨e.epochInBlock.trans e.openerAt,e.opener.isLt⟩
    obtain ⟨a,ha⟩ := e.hopen
    have hvisit : smallVisit I e.opener := ⟨a,ha.1⟩
    have hp : ¬ BlockPair I start e.opener := fun ⟨q⟩ => seedOpen_not_pairBirth ha q.pairBirth
    have hor := e.firstEarliest e.opener e.openerAt hvisit
    have hstage := not_ready_until_first_open e e.opener.val ⟨hor,le_rfl⟩
    simp only [phaseBefore,dif_pos hop]
    change (if smallVisit I e.opener then advance (phaseBefore I start e.opener.val) (blockOutcome I start e.opener) else _) = .second
    rcases hstage with hs | hs <;> simp [hvisit,advance,blockOutcome,hp,e.hopen,hs]
  · intro u hu₁ hu₂ hvis
    exact (not_le_of_gt hu₂) (e.secondEarliest u hu₁ hvis)

/-- The two earliest trials of a completed epoch really appear in the
uncensored real trial list, and retain their original clock indices. -/
theorem EpochTrials.mem_real_records {I : Input A} {start : ℕ} {t : Clock I} {p : PairCompletion I start t}
    (e : EpochTrials p) (stop : ℕ) (ht : t.val < stop) :
    e.firstTrial ∈ trialClocks I start stop ∧ e.secondTrial ∈ trialClocks I start stop := by
  have hf := e.firstEarliest p.first e.seedAt ⟨p.firstLabel,p.opened.1⟩
  have hd := e.secondEarliest t e.openerBeforePair ⟨p.secondLabel,p.smallSecond⟩
  refine ⟨(mem_trialClocks _ _ _ _).mpr ⟨e.epochInBlock.trans e.firstAt,?_,e.hfirst,?_⟩,
    (mem_trialClocks _ _ _ _).mpr ⟨?_,?_,e.hsecond,?_⟩⟩
  · exact (show e.firstTrial.val < t.val from hf.trans_lt p.ordered).trans ht
  · rw [first_trial_phase e]; rfl
  · exact e.epochInBlock.trans (e.openerAt.trans e.openerBeforeSecond.le)
  · exact (show e.secondTrial.val ≤ t.val from hd).trans_lt ht
  · rw [second_trial_phase e]; rfl

/-- Real trials at either seed or the literal W, R, boundary alternative.
The theorem does not choose only successful trial pairs; all its indices
belong to the same prefix-recording, nonresampling scheme. -/
theorem actual_completed_epoch_charge {I : Input A} (hl : I.Legal) {start stop : ℕ} {t : Clock I}
    (p : PairCompletion I start t) (ht : t.val < stop) :
    ∃ e : EpochTrials p, e.firstTrial ∈ trialClocks I start stop ∧ e.secondTrial ∈ trialClocks I start stop ∧
      ((e.firstTrial = p.first ∧ e.secondTrial = t) ∨
       (∃ u : Clock I, e.epoch ≤ u.val ∧ u < t ∧ OtherSmall I u) ∨
       (∃ u : Clock I, e.epoch ≤ u.val ∧ u < t ∧ Cancelled I e.firstTrial u) ∨
       ∃ q : PairCompletion I 0 e.firstTrial, q.first.val < start) := by
  obtain ⟨e⟩ := actual_epoch_trials hl p
  obtain ⟨hf,hs⟩ := e.mem_real_records stop ht
  exact ⟨e,hf,hs,completed_epoch_charge hl p e⟩

end BFAsymptotic.WarmClock
