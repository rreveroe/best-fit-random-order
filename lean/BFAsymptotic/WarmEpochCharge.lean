import BFAsymptotic.WarmEpochExtraction

namespace BFAsymptotic.WarmClock
open scoped Classical

variable {A : Type*}

/-- A contaminated completion is indexed by its actual finishing clock,
not by a sampled size pair or by any padding coordinate. -/
structure Contaminated (I : Input A) (start stop : ℕ) (t : Clock I) where
  pair : PairCompletion I start t
  trials : EpochTrials pair
  within : t.val < stop
  bad : ¬ (trials.firstTrial = pair.first ∧ trials.secondTrial = t)

abbrev BadCompletion (I : Input A) (start stop : ℕ) :=
  {t : Clock I // Nonempty (Contaminated I start stop t)}

abbrev WCredit (I : Input A) (start stop : ℕ) :=
  {u : Clock I // start ≤ u.val ∧ u.val < stop ∧ OtherSmall I u}

abbrev RCredit (I : Input A) (start stop : ℕ) :=
  {u : Clock I // start ≤ u.val ∧ u.val < stop ∧ ∃ f, Cancelled I f u}

abbrev Credit (I : Input A) (start stop : ℕ) := WCredit I start stop ⊕ RCredit I start stop ⊕ Unit

private def in_epoch {I : Input A} {start stop : ℕ} {t : Clock I} (z : Contaminated I start stop t) :
    Credit I start stop → Prop
  | .inl u => z.trials.epoch ≤ u.val.val ∧ u.val < t
  | .inr (.inl u) => z.trials.epoch ≤ u.val.val ∧ u.val < t
  | .inr (.inr _) => ∃ q : PairCompletion I 0 z.trials.firstTrial, q.first.val < start

private theorem exists_credit {I : Input A} (hl : I.Legal) {start stop : ℕ} {t : Clock I}
    (z : Contaminated I start stop t) : ∃ c, in_epoch z c := by
  rcases completed_epoch_charge hl z.pair z.trials with h | h | h | h
  · exact (z.bad h).elim
  · obtain ⟨u,hu,hut,hW⟩ := h
    exact ⟨.inl ⟨u,z.trials.epochInBlock.trans hu,(show u.val < t.val from hut).trans z.within,hW⟩,hu,hut⟩
  · obtain ⟨u,hu,hut,hR⟩ := h
    exact ⟨.inr (.inl ⟨u,z.trials.epochInBlock.trans hu,(show u.val < t.val from hut).trans z.within,_,hR⟩),hu,hut⟩
  · exact ⟨.inr (.inr ()),h⟩

/-- Each contaminated actual completion consumes a distinct W or R visit
or the single boundary token. Both ends of an interval use the original
clock, which prevents reuse across two different epochs. -/
theorem contamination_injection (I : Input A) (hl : I.Legal) (start stop : ℕ) :
    Nonempty (BadCompletion I start stop ↪ Credit I start stop) := by
  let cert (t : BadCompletion I start stop) := Classical.choice t.property
  let charge (t : BadCompletion I start stop) := Classical.choose (exists_credit hl (cert t))
  have hcharge (t : BadCompletion I start stop) : in_epoch (cert t) (charge t) :=
    Classical.choose_spec (exists_credit hl (cert t))
  have hsep {t u : BadCompletion I start stop} (htu : t.val < u.val) : charge t ≠ charge u := by
    intro h
    have hbefore : t.val.val < (cert u).trials.epoch := by
      by_contra! hbefore
      exact (cert u).trials.noEarlierPair t.val hbefore htu ⟨(cert t).pair⟩
    have h₁ := hcharge t
    have h₂ := hcharge u
    rw [← h] at h₂
    cases hc : charge t with
    | inl c =>
      rw [hc] at h₁ h₂
      exact (not_lt_of_ge (hbefore.le.trans h₂.1)) (show c.val.val < t.val.val from h₁.2)
    | inr q =>
      cases q with
      | inl c =>
        rw [hc] at h₁ h₂
        exact (not_lt_of_ge (hbefore.le.trans h₂.1)) (show c.val.val < t.val.val from h₁.2)
      | inr one =>
        rw [hc] at h₁ h₂
        obtain ⟨p,hp⟩ := h₁
        obtain ⟨q,hq⟩ := h₂
        have he := crossing_pair_unique hl start p q
          ⟨hp,(cert t).trials.epochInBlock.trans (cert t).trials.firstAt⟩
          ⟨hq,(cert u).trials.epochInBlock.trans (cert u).trials.firstAt⟩
        have hh := (cert t).trials.firstEarliest (cert t).pair.first (cert t).trials.seedAt
          ⟨(cert t).pair.firstLabel,(cert t).pair.opened.1⟩
        have ht₁ : (cert t).trials.firstTrial.val < t.val.val := hh.trans_lt (cert t).pair.ordered
        have hu₁ := (cert u).trials.firstAt
        rw [← he] at hu₁
        omega
  refine ⟨⟨charge,?_⟩⟩
  intro t u he
  apply Subtype.ext
  by_contra h
  rcases lt_or_gt_of_ne h with ht | ht
  · exact hsep ht he
  · exact hsep ht he.symm

/-- Bound the number of unusable virtual SS slots by the two real
categories of visits, plus one carry across the block boundary. -/
theorem contamination_card (I : Input A) (hl : I.Legal) (start stop : ℕ) :
    Fintype.card (BadCompletion I start stop) ≤
      Fintype.card (WCredit I start stop) + Fintype.card (RCredit I start stop) + 1 := by
  obtain ⟨e⟩ := contamination_injection I hl start stop
  have h := Fintype.card_le_of_injective e e.injective
  simpa [Credit,Fintype.card_sum,Nat.add_assoc] using h

end BFAsymptotic.WarmClock
