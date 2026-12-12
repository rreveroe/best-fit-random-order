import BFAsymptotic.WarmResidualMaskedScore

namespace BFAsymptotic.WarmClock
open scoped Classical

noncomputable section
variable {A : Type*}

namespace ClockPrefix
variable {I K : Input A} {k : ℕ}

private theorem smallVisit_iff (h : ClockPrefix I K k) (u : Clock I) (hu : u.val < k) :
    smallVisit I u ↔ smallVisit K (Fin.cast h.length u) := exists_congr (h.small u hu)

private def moveTrials (h : ClockPrefix I K k) {start : ℕ} {t : Clock I} (ht : t.val < k)
    {p : PairCompletion I start t} (e : EpochTrials p) : EpochTrials (h.completion ht p) := by
  have hfirst : e.firstTrial.val < k := by
    have hh : e.firstTrial ≤ p.first := e.firstEarliest _ e.seedAt ⟨p.firstLabel,p.opened.1⟩
    exact Nat.lt_trans (Fin.lt_def.mp (hh.trans_lt p.ordered)) ht
  have hopen : e.opener.val < k := Nat.lt_trans (Fin.lt_def.mp e.openerBeforePair) ht
  have hsecond : e.secondTrial.val < k := by
    have hh : e.secondTrial ≤ t := e.secondEarliest t e.openerBeforePair ⟨p.secondLabel,p.smallSecond⟩
    exact Nat.lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hh) ht
  refine {
    epoch := e.epoch
    firstTrial := Fin.cast h.length e.firstTrial
    opener := Fin.cast h.length e.opener
    secondTrial := Fin.cast h.length e.secondTrial
    prev := ?_
    epochInBlock := e.epochInBlock
    firstAt := e.firstAt
    openerAt := e.openerAt
    seedAt := e.seedAt
    openerBeforeSecond := e.openerBeforeSecond
    openerBeforePair := e.openerBeforePair
    hfirst := (h.smallVisit_iff _ hfirst).mp e.hfirst
    hsecond := (h.smallVisit_iff _ hsecond).mp e.hsecond
    hopen := (exists_congr (h.opened _ hopen)).mp e.hopen
    firstEarliest := ?_
    openEarliest := ?_
    secondEarliest := ?_
    noEarlierPair := ?_ }
  · rcases e.prev with hh | ⟨q,hq,hq'⟩
    · exact Or.inl hh
    · have hs : e.epoch ≤ k := e.seedAt.trans ((Fin.le_iff_val_le_val.mp p.ordered.le).trans ht.le)
      have hqk : q.val+1 ≤ k := hq ▸ hs
      have hlt : q.val < k := Nat.lt_of_succ_le hqk
      exact Or.inr ⟨Fin.cast h.length q,hq,(h.block_pair _ q hlt).mp hq'⟩
  · intro u hu hs
    by_cases hh : u.val < k
    · exact e.firstEarliest (Fin.cast h.length.symm u) hu (by simpa using (h.symm.smallVisit_iff u hh).mp hs)
    · exact hfirst.le.trans (Nat.le_of_not_gt hh)
  · intro u hu hs
    by_cases hh : u.val < k
    · exact e.openEarliest (Fin.cast h.length.symm u) hu (by
        obtain ⟨a,ha⟩ := hs
        exact ⟨a,(h.symm.opened u hh a).mp ha⟩)
    · exact hopen.le.trans (Nat.le_of_not_gt hh)
  · intro u hu hs
    by_cases hh : u.val < k
    · exact e.secondEarliest (Fin.cast h.length.symm u) hu (by simpa using (h.symm.smallVisit_iff u hh).mp hs)
    · exact hsecond.le.trans (Nat.le_of_not_gt hh)
  · intro u hu hlt hs
    exact e.noEarlierPair (Fin.cast h.length.symm u) hu hlt ((h.symm.block_pair start u (Nat.lt_trans hlt ht)).mp hs)

private def moveVirtual (h : ClockPrefix I K k) {start stop : ℕ} (hstop : stop ≤ k)
    {b t : Clock I} (ht : t.val < stop) (v : VirtualSS I start stop b t) :
    VirtualSS K start stop (Fin.cast h.length b) (Fin.cast h.length t) := by
  have hb := v.completeInBlock.trans_le hstop
  let e := v.trials
  have hF : e.firstTrial.val < k := by
    have hh := e.firstEarliest v.pair.first e.seedAt ⟨v.pair.firstLabel,v.pair.opened.1⟩
    exact Nat.lt_trans (Fin.lt_def.mp (hh.trans_lt v.pair.ordered)) hb
  have hS : e.secondTrial.val < k := by
    have hh := e.secondEarliest b e.openerBeforePair ⟨v.pair.secondLabel,v.pair.smallSecond⟩
    exact Nat.lt_of_le_of_lt hh hb
  exact ⟨h.completion hb v.pair,h.moveTrials hb e,v.completeInBlock,v.x,v.y,v.demand,
    (h.small _ hF _).mp v.firstSmall,(h.small _ hS _).mp v.secondSmall,
    (h.small _ (ht.trans_le hstop) _).mp v.smallDemand,v.later,by rw [← h.size]; exact v.fitsVirtual⟩

private theorem score_le (h : ClockPrefix I K k) (start stop : ℕ) (hstop : stop ≤ k) (reserved : Finset A) :
    virtualBlockScore I start stop reserved ≤ virtualBlockScore K start stop reserved := by
  obtain ⟨E,hE,hvalid⟩ := virtual_score_witness I start stop reserved
  let e := finCongr h.length
  let f := (Equiv.prodCongr e e).toEmbedding
  have hm (b t : Clock K) (hw : (b,t) ∈ E.map f) : (e.symm b,e.symm t) ∈ E := by
    obtain ⟨⟨p,q⟩,hp,he⟩ := Finset.mem_map.mp hw
    have h₁ : e p = b := congrArg Prod.fst he
    have h₂ : e q = t := congrArg Prod.snd he
    rwa [← h₁,← h₂,e.symm_apply_apply,e.symm_apply_apply]
  have hv : VirtualBlockEdges K start stop reserved (E.map f) := by
    constructor
    · exact ⟨fun b t u ht hu => e.symm.injective (hvalid.1.1 _ _ _ (hm b t ht) (hm b u hu)),
        fun b c t hb hc => e.symm.injective (hvalid.1.2 _ _ _ (hm b t hb) (hm c t hc))⟩
    · intro b t hw
      obtain ⟨⟨p,q⟩,hp,he⟩ := Finset.mem_map.mp hw
      have h₁ : Fin.cast h.length p = b := congrArg Prod.fst he
      have h₂ : Fin.cast h.length q = t := congrArg Prod.snd he
      subst b; subst t
      obtain ⟨hb,hb',ht,ht',⟨a,ha,hr⟩,⟨v⟩⟩ := hvalid.2 p q hp
      exact ⟨hb,hb',ht,ht',⟨a,(h.small _ (ht'.trans_le hstop) a).mp ha,hr⟩,⟨h.moveVirtual hstop ht' v⟩⟩
  simpa only [Finset.card_map,hE] using hv.card_le_score

/-- Same past and same block actions suffice. In particular an arbitrary
extra action or repeated label in the unsampled suffix cannot affect Z. -/
theorem virtual_score_eq (h : ClockPrefix I K k) (start stop : ℕ) (hstop : stop ≤ k) (reserved : Finset A) :
    virtualBlockScore I start stop reserved = virtualBlockScore K start stop reserved :=
  le_antisymm (h.score_le start stop hstop reserved) (h.symm.score_le start stop hstop reserved)

theorem completion_count_eq (h : ClockPrefix I K k) (start stop : ℕ) (hstop : stop ≤ k) :
    (blockCompletions I start stop).card = (blockCompletions K start stop).card := by
  let e := finCongr h.length
  have he : (blockCompletions I start stop).map e.toEmbedding = blockCompletions K start stop := by
    ext u
    obtain ⟨v,rfl⟩ := e.surjective u
    simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,blockCompletions,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨h₀,h₁⟩
      exact ⟨h₀,(h.block_pair start v (h₀.trans_le hstop)).mp h₁⟩
    · rintro ⟨h₀,h₁⟩
      exact ⟨h₀,(h.block_pair start v (h₀.trans_le hstop)).mpr h₁⟩
  rw [← he,Finset.card_map]

end ClockPrefix
end
end BFAsymptotic.WarmClock
