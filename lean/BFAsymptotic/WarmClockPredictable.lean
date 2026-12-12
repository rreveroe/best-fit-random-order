import BFAsymptotic.WarmCausalPolicy

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTrials
open scoped Classical

variable {A : Type*}

/-- Agreement is required only at strictly earlier actions. In particular
no condition below identifies the current small label with another. -/
structure ClockPrefix (I K : Input A) (k : ℕ) : Prop where
  length : I.n = K.n
  initial : I.initial = K.initial
  size : I.size = K.size
  actions : ∀ t < k, I.action t = K.action t

namespace ClockPrefix
variable {I K : Input A} {k : ℕ}

theorem symm (h : ClockPrefix I K k) : ClockPrefix K I k :=
  ⟨h.length.symm,h.initial.symm,h.size.symm,fun t ht => (h.actions t ht).symm⟩

theorem frame (h : ClockPrefix I K k) (t : ℕ) (ht : t ≤ k) : I.frame t = K.frame t := by
  induction t with
  | zero => simp only [Input.frame,h.initial]
  | succ t ih => rw [Input.frame,Input.frame,ih (by omega),h.size,h.actions t (by omega)]

theorem dest (h : ClockPrefix I K k) (t : ℕ) (ht : t < k) : I.dest t = K.dest t := by
  rw [Input.dest,Input.dest,h.frame t ht.le,h.size,h.actions t ht]

theorem small (h : ClockPrefix I K k) (t : Clock I) (ht : t.val < k) (a : A) :
    SmallAt I t a ↔ SmallAt K (Fin.cast h.length t) a := by
  unfold SmallAt
  rw [Fin.coe_cast,h.size,h.actions t ht]

theorem opened (h : ClockPrefix I K k) (t : Clock I) (ht : t.val < k) (a : A) :
    SeedOpen I t a ↔ SeedOpen K (Fin.cast h.length t) a := by
  unfold SeedOpen
  rw [h.small t ht a,Fin.coe_cast,h.frame t ht.le,h.size]

def completion (h : ClockPrefix I K k) {start : ℕ} {t : Clock I} (ht : t.val < k)
    (p : PairCompletion I start t) : PairCompletion K start (Fin.cast h.length t) where
  first := Fin.cast h.length p.first
  firstLabel := p.firstLabel
  secondLabel := p.secondLabel
  bin := p.bin
  seed := p.seed
  inBlock := p.inBlock
  ordered := p.ordered
  opened := (h.opened p.first (Nat.lt_trans (Fin.lt_def.mp p.ordered) ht) p.firstLabel).mp p.opened
  openedIndex := by
    simpa only [Fin.coe_cast,← h.frame p.first.val (Nat.lt_trans (Fin.lt_def.mp p.ordered) ht).le] using p.openedIndex
  preSeed := by simpa only [Fin.coe_cast,← h.frame t.val ht.le] using p.preSeed
  single := p.single
  sameSize := by simpa only [← h.size] using p.sameSize
  untouched := by
    intro u hu hu'
    rw [← h.dest u (hu'.trans ht)]
    exact p.untouched u hu hu'
  smallSecond := (h.small t ht p.secondLabel).mp p.smallSecond
  landed := by simpa only [Fin.coe_cast,← h.dest t.val ht] using p.landed

theorem block_pair (h : ClockPrefix I K k) (start : ℕ) (t : Clock I) (ht : t.val < k) :
    BlockPair I start t ↔ BlockPair K start (Fin.cast h.length t) := by
  constructor
  · rintro ⟨p⟩; exact ⟨h.completion ht p⟩
  · rintro ⟨p⟩
    have p' := h.symm.completion (show (Fin.cast h.length t).val < k from ht) p
    simpa only [Fin.cast_cast,Fin.cast_eq_self] using (show Nonempty _ from ⟨p'⟩)

theorem outcome (h : ClockPrefix I K k) (start : ℕ) (t : Clock I) (ht : t.val < k) :
    blockOutcome I start t = blockOutcome K start (Fin.cast h.length t) := by
  have ho : (∃ a, SeedOpen I t a) ↔ ∃ a, SeedOpen K (Fin.cast h.length t) a := exists_congr (h.opened t ht)
  have hp := h.block_pair start t ht
  unfold blockOutcome
  rw [propext ho,propext hp]

theorem phase (h : ClockPrefix I K k) (start : ℕ) (t : ℕ) (ht : t ≤ k) :
    phaseBefore I start t = phaseBefore K start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hi := ih (by omega)
    by_cases H : start ≤ t ∧ t < I.n
    · have H' : start ≤ t ∧ t < K.n := by simpa only [← h.length] using H
      have hk : t < k := Nat.lt_of_succ_le ht
      have hv : smallVisit I (⟨t,H.2⟩ : Clock I) ↔ smallVisit K (⟨t,H'.2⟩ : Clock K) :=
        exists_congr (h.small ⟨t,H.2⟩ hk)
      have ho : blockOutcome I start ⟨t,H.2⟩ = blockOutcome K start ⟨t,H'.2⟩ :=
        h.outcome start ⟨t,H.2⟩ hk
      simp only [phaseBefore,dif_pos H,dif_pos H',hi,propext hv,ho]
    · have H' : ¬ (start ≤ t ∧ t < K.n) := by simpa only [← h.length] using H
      simp only [phaseBefore,dif_neg H,dif_neg H',hi]

end ClockPrefix

/-- At a fixed ordinary small position, conditional on the mask, the
choice to keep that coordinate is unchanged by changing that letter or
any later letter. External moves before it are rerun on the same prefix. -/
theorem CausalPolicy.record_flag_predictable {m u : ℕ} (P : CausalPolicy A m u)
    (initial : State) (size : A → ℝ) (w v : Fin m → A) (start : ℕ) (j : Fin m)
    (h : ∀ i < j, w i = v i) :
    wants (phaseBefore (P.run initial size w) start (P.calendar (.inl j)).val) =
      wants (phaseBefore (P.run initial size v) start (P.calendar (.inl j)).val) := by
  have hv := P.visible_history initial size w v (P.calendar (.inl j)).val
    (fun i hi => h i (P.chronological.lt_iff_lt.mp hi))
  have hh : ClockPrefix (P.run initial size w) (P.run initial size v) (P.calendar (.inl j)).val :=
    ⟨rfl,rfl,rfl,hv.2⟩
  rw [hh.phase start _ le_rfl]

end BFAsymptotic.WarmClock
