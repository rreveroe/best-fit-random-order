import BFAsymptotic.WarmEpochRanks

namespace BFAsymptotic.WarmClock
open WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*}

/-- Chronological enumeration of actual in-block completions. The code
uses the original time order, with no sorting by data size. -/
def completedClock (I : Input A) (start stop : ℕ) : Fin (blockCompletions I start stop).card ↪o Clock I :=
  (blockCompletions I start stop).orderEmbOfFin rfl

theorem completedClock_inside (I : Input A) (start stop : ℕ) (j : Fin (blockCompletions I start stop).card) :
    (completedClock I start stop j).val < stop ∧ BlockPair I start (completedClock I start stop j) :=
  (Finset.mem_filter.mp ((blockCompletions I start stop).orderEmbOfFin_mem rfl j)).2

theorem completedClock_rank (I : Input A) (start stop : ℕ) (j : Fin (blockCompletions I start stop).card) :
    (blockCompletions I start (completedClock I start stop j).val).card = j.val := by
  let C := blockCompletions I start stop
  let f := completedClock I start stop
  let R := Finset.univ.filter (fun i : Fin C.card => i.val < j.val)
  have hR : R.card = j.val := prefix_indices_card C.card j.val j.isLt.le
  have he : R.map f.toEmbedding = blockCompletions I start (f j).val := by
    ext t
    constructor
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.strictMono ((Finset.mem_filter.mp hi).2),
        (completedClock_inside I start stop i).2⟩
    · intro ht
      obtain ⟨ht,hp⟩ := (Finset.mem_filter.mp ht).2
      have hfin : t ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht.trans (completedClock_inside I start stop j).1,hp⟩
      let i := (C.orderIsoOfFin rfl).symm ⟨t,hfin⟩
      have hh : f i = t := congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨t,hfin⟩)
      rw [← hh] at ht
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.strictMono.lt_iff_lt.mp ht⟩,hh⟩
  rw [← he,Finset.card_map,hR]

/-- Every trial of a later completed epoch follows the earlier epoch's
actual birth. Thus birth clocks, not the virtual trial order alone,
certify strict admissibility of an interface. -/
theorem EpochTrials.after_prior_completion {I : Input A} {start : ℕ} {t : Clock I}
    {p : PairCompletion I start t} (e : EpochTrials p) (c : Clock I) (hc : c < t) (hC : BlockPair I start c) :
    c < e.firstTrial ∧ c < e.secondTrial := by
  have h : c.val < e.epoch := by
    by_contra hn
    exact e.noEarlierPair c (Nat.le_of_not_gt hn) hc hC
  exact ⟨h.trans_le e.firstAt,h.trans (e.openerAt.trans_lt e.openerBeforeSecond)⟩

theorem EpochTrials.trial_order {I : Input A} {start : ℕ} {t : Clock I}
    {p : PairCompletion I start t} (e : EpochTrials p) : e.firstTrial < e.secondTrial := by
  obtain ⟨a,ha⟩ := e.hopen
  exact (e.firstEarliest e.opener e.openerAt ⟨a,ha.1⟩).trans_lt e.openerBeforeSecond

end
end BFAsymptotic.WarmClock
