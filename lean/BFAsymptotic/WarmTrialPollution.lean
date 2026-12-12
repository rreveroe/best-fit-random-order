import BFAsymptotic.WarmClockTrials

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag
open scoped Classical

variable {A : Type*}

/-- Item-level W: a regular small placement other than the first or
second genuine small seed of a new bin. -/
def OtherSmall (I : Input A) (t : Clock I) : Prop := smallVisit I t ∧ ¬ SeedEvent I t

/-- R: the first fill of a new regular S singleton is not a regular S.
External skips have no landing, and cannot witness this charge. -/
def Cancelled (I : Input A) (f u : Clock I) : Prop :=
  (∃ a, SeedOpen I f a) ∧ Next I f u ∧ ¬ smallVisit I u

private theorem seed_dest {I : Input A} {t : Clock I} {a : A} (h : SeedOpen I t a) :
    I.dest t = some (I.frame t.val).length := by simp [Input.dest,land,h.1.1,h.2]

private theorem seed_open_record {I : Input A} {t : Clock I} {a : A} (h : SeedOpen I t a) :
    (I.frame (t.val+1))[(I.frame t.val).length]? = some ⟨I.size a,false,[S]⟩ := by
  have hr : role (I.size a) = S := if_neg (not_lt_of_ge h.1.2)
  simp [Input.frame,replay,h.1.1,h.2,openBin,hr]

/-- The waiting singleton stays exactly as opened up to a quiet tick. -/
theorem seed_waiting_record {I : Input A} {f : Clock I} {a : A} (hf : SeedOpen I f a)
    (t : ℕ) (hlt : f.val < t)
    (hquiet : ∀ u : ℕ, f.val < u → u < t → I.dest u ≠ I.dest f) :
    (I.frame t)[(I.frame f.val).length]? = some ⟨I.size a,false,[S]⟩ := by
  let j := (I.frame f.val).length
  have he := I.untouched (f.val+1) t j hlt (fun u hu₁ hu₂ hd => hquiet u hu₁ hu₂ (hd.trans (seed_dest hf).symm))
  exact he.trans (seed_open_record hf)

/-- If the first recorded trial really was the correct opener but the
second trial arrived too early, that second trial is a W item. It can
neither open past the compatible singleton nor form a different SS. -/
theorem waiting_small_is_other {I : Input A} (hl : I.Legal) {start : ℕ} {t u : Clock I}
    (p : PairCompletion I start t) (h₁ : p.first < u) (h₂ : u < t) (hu : smallVisit I u) :
    OtherSmall I u := by
  refine ⟨hu,?_⟩
  intro h
  rcases h with ⟨a,ha⟩ | hp
  · have hstay := seed_waiting_record p.opened u.val h₁ (fun k hk₁ hk₂ => by
      rw [seed_dest p.opened,← p.openedIndex]; exact p.untouched k hk₁ (hk₂.trans h₂))
    obtain ⟨hj,he⟩ := List.getElem?_eq_some_iff.mp hstay
    let i : Fin (I.frame u.val).length := ⟨(I.frame p.first.val).length,hj⟩
    have hload : (loads (I.frame u.val)).get (idx _ i) = I.size p.firstLabel := by
      rw [get_loads,show (I.frame u.val).get i = ⟨I.size p.firstLabel,false,[S]⟩ from he]
    have hh := (target_eq_none_iff _ _).mp ha.2 (idx _ i)
    rw [hload] at hh
    linarith only [hh,p.opened.1.2,ha.1.2]
  · have he := pair_before_pending_seed I hl p.ordered p.opened p.openedIndex
      p.preSeed p.single p.untouched h₂ hp
    exact (not_lt_of_ge h₁.le he)

/-- An early first trial that opened a different small singleton and does
not lead to an earlier in-block pair must be cancelled inside this epoch.
Charge its first later occupant once, not every action before the pair. -/
theorem early_open_charge {I : Input A} (hl : I.Legal) {start : ℕ} {t f : Clock I} {a : A}
    (p : PairCompletion I start t) (hf : SeedOpen I f a) (hstart : start ≤ f.val)
    (hearly : f < p.first)
    (hn : ∀ u : Clock I, f < u → u < t → ¬ BlockPair I start u) :
    ∃ u : Clock I, f < u ∧ u < t ∧ Cancelled I f u := by
  have hft : f < t := hearly.trans p.ordered
  have hhas : ∃ u : Clock I, f < u ∧ u.val < t.val ∧ I.dest u = I.dest f := by
    by_contra h
    have hquiet (endAt : ℕ) (hend : endAt ≤ t.val) (u : ℕ) (hu₁ : f.val < u) (hu₂ : u < endAt) :
        I.dest u ≠ I.dest f := by
      intro hd
      have hu₃ : u < t.val := hu₂.trans_le hend
      exact h ⟨⟨u,hu₃.trans t.isLt⟩,hu₁,hu₃,hd⟩
    have hₜ := seed_waiting_record hf t.val hft (hquiet t.val le_rfl)
    have hₛ := seed_waiting_record hf p.first.val hearly (hquiet p.first.val p.ordered.le)
    obtain ⟨hₜj,hₜbox⟩ := List.getElem?_eq_some_iff.mp hₜ
    obtain ⟨hpj,hpbox⟩ := List.getElem?_eq_some_iff.mp p.preSeed
    obtain ⟨_,_,hseg⟩ := I.prefix_segment hl t.val t.isLt.le
    let i : Fin (I.frame t.val).length := ⟨(I.frame f.val).length,hₜj⟩
    let j : Fin (I.frame t.val).length := ⟨p.bin,hpj⟩
    have hi : SingleSeed ((I.frame t.val).get i) := by
      rw [show (I.frame t.val).get i = ⟨I.size a,false,[S]⟩ from hₜbox]; exact ⟨rfl,rfl⟩
    have hj : SingleSeed ((I.frame t.val).get j) := by
      rw [show (I.frame t.val).get j = p.seed from hpbox]; exact p.single
    have he : (I.frame f.val).length = p.bin := congrArg Fin.val (single_seed_unique I.initial hl.1 hseg i j hi hj)
    have hlt := (List.getElem?_eq_some_iff.mp hₛ).choose
    rw [he,p.openedIndex] at hlt
    exact Nat.lt_irrefl _ hlt
  obtain ⟨u,hut,hu⟩ := least_touch_before hhas
  refine ⟨u,hu.1,hut,⟨⟨a,hf⟩,hu,?_⟩⟩
  intro hv
  obtain ⟨a',ha'⟩ := hv
  have huquiet : ∀ k : ℕ, f.val < k → k < u.val → I.dest k ≠ I.dest f := by
    intro k h₁ h₂
    exact hu.2.2 ⟨k,h₂.trans u.isLt⟩ h₁ h₂
  have hpre := seed_waiting_record hf u.val hu.1 huquiet
  let q : PairCompletion I start u := {
    first := f
    firstLabel := a
    secondLabel := a'
    bin := (I.frame f.val).length
    seed := ⟨I.size a,false,[S]⟩
    inBlock := hstart
    ordered := hu.1
    opened := hf
    openedIndex := rfl
    preSeed := hpre
    single := ⟨rfl,rfl⟩
    sameSize := rfl
    untouched := fun k h₁ h₂ hd => huquiet k h₁ h₂ (hd.trans (seed_dest hf).symm)
    smallSecond := ha'
    landed := hu.2.1.trans (seed_dest hf) }
  exact hn u hu.1 hut ⟨q⟩

/-- A completed SS before the first opener *within an epoch* cannot be
silently used as an in-block trial. A crossing pair, if there is one,
uses the one eligible singleton carried across the block boundary. -/
theorem first_nonopening_trial {I : Input A} (hl : I.Legal) {start epoch : ℕ} {f : Clock I}
    (hf : smallVisit I f) (hlo : epoch ≤ f.val)
    (hfirst : ∀ u : Clock I, epoch ≤ u.val → u < f → ¬ smallVisit I u)
    (hn : ¬ ∃ a, SeedOpen I f a)
    (hprev : epoch = start ∨ ∃ q : Clock I, epoch = q.val+1 ∧ BlockPair I start q) :
    OtherSmall I f ∨ ∃ p : PairCompletion I 0 f, p.first.val < start := by
  by_cases hp : PairBirth I f
  · obtain ⟨p⟩ := pairBirth_has_clock_record I hl hp
    have hbefore : p.first.val < epoch := by
      by_contra! he
      exact hfirst p.first he p.ordered ⟨p.firstLabel,p.opened.1⟩
    right
    rcases hprev with rfl | ⟨q,hq,⟨qpair⟩⟩
    · exact ⟨p,hbefore⟩
    · have hqf : q < f := by change q.val < f.val; omega
      have h := pair_before_pending_seed I hl p.ordered p.opened p.openedIndex
        p.preSeed p.single p.untouched hqf qpair.pairBirth
      change q.val < p.first.val at h
      omega
  · exact Or.inl ⟨hf,fun h => h.elim hn hp⟩

/-- Timing of the two real trials of a completed epoch, using only the
first small, the first opening, and the first small after that opening.
No condition asserts that these choices agree with the successful seeds. -/
structure EpochTrials {I : Input A} {start : ℕ} {t : Clock I} (p : PairCompletion I start t) where
  epoch : ℕ
  firstTrial : Clock I
  opener : Clock I
  secondTrial : Clock I
  prev : epoch = start ∨ ∃ q : Clock I, epoch = q.val+1 ∧ BlockPair I start q
  epochInBlock : start ≤ epoch
  firstAt : epoch ≤ firstTrial.val
  openerAt : epoch ≤ opener.val
  seedAt : epoch ≤ p.first.val
  openerBeforeSecond : opener < secondTrial
  openerBeforePair : opener < t
  hfirst : smallVisit I firstTrial
  hsecond : smallVisit I secondTrial
  hopen : ∃ a, SeedOpen I opener a
  firstEarliest : ∀ u : Clock I, epoch ≤ u.val → smallVisit I u → firstTrial ≤ u
  openEarliest : ∀ u : Clock I, epoch ≤ u.val → (∃ a, SeedOpen I u a) → opener ≤ u
  secondEarliest : ∀ u : Clock I, opener < u → smallVisit I u → secondTrial ≤ u
  noEarlierPair : ∀ u : Clock I, epoch ≤ u.val → u < t → ¬ BlockPair I start u

/-- A completed epoch either has both real seed clocks, or supplies one
W, R or crossing-boundary witness. W and R come from that epoch's
calendar interval; a crossing pair is a separate boundary charge. -/
theorem completed_epoch_charge {I : Input A} (hl : I.Legal) {start : ℕ} {t : Clock I}
    (p : PairCompletion I start t) (e : EpochTrials p) :
    (e.firstTrial = p.first ∧ e.secondTrial = t) ∨
    (∃ u : Clock I, e.epoch ≤ u.val ∧ u < t ∧ OtherSmall I u) ∨
    (∃ u : Clock I, e.epoch ≤ u.val ∧ u < t ∧ Cancelled I e.firstTrial u) ∨
    ∃ q : PairCompletion I 0 e.firstTrial, q.first.val < start := by
  have hf := e.firstEarliest p.first e.seedAt ⟨p.firstLabel,p.opened.1⟩
  have hd := e.secondEarliest t e.openerBeforePair ⟨p.secondLabel,p.smallSecond⟩
  by_cases he : e.firstTrial = p.first
  · have ho₀ := e.openEarliest p.first e.seedAt ⟨p.firstLabel,p.opened⟩
    obtain ⟨a,ha⟩ := e.hopen
    have ho₁ := e.firstEarliest e.opener e.openerAt ⟨a,ha.1⟩
    have ho : e.opener = p.first := le_antisymm ho₀ (he ▸ ho₁)
    by_cases hsame : e.secondTrial = t
    · exact Or.inl ⟨he,hsame⟩
    · have hd' := lt_of_le_of_ne hd hsame
      have hu : p.first < e.secondTrial := ho ▸ e.openerBeforeSecond
      exact Or.inr (Or.inl ⟨e.secondTrial,le_trans e.seedAt hu.le,hd',waiting_small_is_other hl p hu hd' e.hsecond⟩)
  · have hf' := lt_of_le_of_ne hf he
    by_cases h : ∃ a, SeedOpen I e.firstTrial a
    · obtain ⟨a,ha⟩ := h
      obtain ⟨u,hu,hut,hc⟩ := early_open_charge hl p ha (e.epochInBlock.trans e.firstAt) hf'
        (fun u hu hu' => e.noEarlierPair u (e.firstAt.trans hu.le) hu')
      exact Or.inr (Or.inr (Or.inl ⟨u,e.firstAt.trans hu.le,hut,hc⟩))
    · have hfirst : ∀ u : Clock I, e.epoch ≤ u.val → u < e.firstTrial → ¬ smallVisit I u := by
        intro u h₁ h₂ h₃
        exact (not_le_of_gt h₂) (e.firstEarliest u h₁ h₃)
      rcases first_nonopening_trial hl e.hfirst e.firstAt hfirst h e.prev with hW | hB
      · exact Or.inr (Or.inl ⟨e.firstTrial,e.firstAt,hf'.trans p.ordered,hW⟩)
      · exact Or.inr (Or.inr (Or.inr hB))

/-- A boundary can carry at most one new regular small singleton that
later reaches a pair. Hence two distinct cross-boundary completions
cannot use the same boundary charge. -/
theorem crossing_pair_unique {I : Input A} (hl : I.Legal) (boundary : ℕ) {t u : Clock I}
    (p : PairCompletion I 0 t) (q : PairCompletion I 0 u)
    (hp : p.first.val < boundary ∧ boundary ≤ t.val)
    (hq : q.first.val < boundary ∧ boundary ≤ u.val) : t = u := by
  have h₁ := seed_waiting_record p.opened boundary hp.1 (fun k h₁ h₂ => by
    rw [seed_dest p.opened,← p.openedIndex]; exact p.untouched k h₁ (h₂.trans_le hp.2))
  have h₂ := seed_waiting_record q.opened boundary hq.1 (fun k h₁ h₂ => by
    rw [seed_dest q.opened,← q.openedIndex]; exact q.untouched k h₁ (h₂.trans_le hq.2))
  rw [← p.openedIndex] at h₁
  rw [← q.openedIndex] at h₂
  obtain ⟨hi,hei⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hj,hej⟩ := List.getElem?_eq_some_iff.mp h₂
  obtain ⟨_,_,hpre⟩ := I.prefix_segment hl boundary (hp.2.trans t.isLt.le)
  have hip : SingleSeed ((I.frame boundary).get ⟨p.bin,hi⟩) := by
    rw [show (I.frame boundary).get ⟨p.bin,hi⟩ = ⟨I.size p.firstLabel,false,[S]⟩ from hei]
    exact ⟨rfl,rfl⟩
  have hjq : SingleSeed ((I.frame boundary).get ⟨q.bin,hj⟩) := by
    rw [show (I.frame boundary).get ⟨q.bin,hj⟩ = ⟨I.size q.firstLabel,false,[S]⟩ from hej]
    exact ⟨rfl,rfl⟩
  have he : p.bin = q.bin := congrArg Fin.val (single_seed_unique I.initial hl.1 hpre _ _ hip hjq)
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact q.untouched t.val (hq.1.trans_le hp.2) h (p.landed.trans (congrArg some he))
  · exact p.untouched u.val (hp.1.trans_le hq.2) h (q.landed.trans (congrArg some he.symm))

/-- W and R cannot be paid by the same inserted/ordinary visit: W is an
ordinary small visit, while R identifies a first non-small interruption.
Different nonoverlapping epochs cannot share the same charge clock. -/
theorem other_not_cancellation {I : Input A} {f u : Clock I} (w : OtherSmall I u) :
    ¬ Cancelled I f u := fun h => h.2.2 w.1

theorem distinct_charge_of_disjoint_epochs {I : Input A} {ι : Type*} {first last : ι → ℕ}
    (h : ∀ i j, i ≠ j → last i ≤ first j ∨ last j ≤ first i)
    (charge : ι → Clock I) (hc : ∀ i, first i ≤ (charge i).val ∧ (charge i).val < last i) :
    Function.Injective charge := by
  intro i j he
  by_contra hn
  obtain ⟨hi₁,hi₂⟩ := hc i
  obtain ⟨hj₁,hj₂⟩ := hc j
  rw [he] at hi₁ hi₂
  rcases h i j hn with h | h <;> omega

/-- One non-small interruption cannot be both a small-singleton
cancellation and the first occupant that fouls a born L/SS slot. -/
theorem cancellation_disjoint_slot_foul {I : Input A} {f u b : Clock I}
    (hc : Cancelled I f u) (hb : Birth I b) (hn : Next I b u) : False := by
  have h := next_one_slot hc.2.1 hn
  subst b
  obtain ⟨a,ha⟩ := hc.1
  rcases hb with h | h
  · obtain ⟨x,hx,hs,_⟩ := h
    have he := Action.regular.inj (ha.1.1.symm.trans hx)
    subst x
    exact (not_lt_of_ge ha.1.2) hs
  · exact seedOpen_not_pairBirth ha h

/-- The interfering event cancelling an existing singleton cannot also
be the forced opening of an E-headed bin. This isolates that other source
of direct interference debits in the slot ledger. -/
theorem cancellation_not_extra_open {I : Input A} {f u : Clock I}
    (hc : Cancelled I f u) (x : ℝ) : I.action u ≠ .extraOpen x := by
  intro hh
  obtain ⟨a,ha⟩ := hc.1
  have hy (k : ℕ) (hk₁ : f.val < k) (hk₂ : k < u.val) : I.dest k ≠ I.dest f :=
    hc.2.1.2.2 ⟨k,hk₂.trans u.isLt⟩ hk₁ hk₂
  have hz := seed_waiting_record ha u.val hc.2.1.1 hy
  have hj := (List.getElem?_eq_some_iff.mp hz).choose
  have he := hc.2.1.2.1.trans (seed_dest ha)
  simp only [Input.dest,hh,land,Option.some.injEq] at he
  omega

end BFAsymptotic.WarmClock
