import BFAsymptotic.WarmComparisonCharge

namespace BFAsymptotic.WarmClock
open WarmSlots WarmLogged
open scoped Classical

variable {A : Type*}

/-- A virtual comparison uses the two retained records of a completed
pair as if they were its seeds. Their actual labels can only be compared
with strictly later real small visits. -/
structure VirtualSS (I : Input A) (start stop : ℕ) (b t : Clock I) where
  pair : PairCompletion I start b
  trials : EpochTrials pair
  completeInBlock : b.val < stop
  x : A
  y : A
  demand : A
  firstSmall : SmallAt I trials.firstTrial x
  secondSmall : SmallAt I trials.secondTrial y
  smallDemand : SmallAt I t demand
  later : b < t
  fitsVirtual : I.size demand ≤ 1-I.size x-I.size y

private theorem unpolluted_fits {I : Input A} {start stop : ℕ} {b t : Clock I}
    (v : VirtualSS I start stop b t) (hbad : ¬ Nonempty (Contaminated I start stop b)) :
    ∃ a, SmallAt I t a ∧ Fits (fullSlots I) b (I.labelRequest t a) := by
  have hs : v.trials.firstTrial = v.pair.first ∧ v.trials.secondTrial = b := by
    by_contra h
    exact hbad ⟨⟨v.pair,v.trials,v.completeInBlock,h⟩⟩
  have hx : v.x = v.pair.firstLabel := by
    apply Action.regular.inj
    have h := v.firstSmall.1
    rw [hs.1] at h
    exact h.symm.trans v.pair.opened.1.1
  have hy : v.y = v.pair.secondLabel := by
    apply Action.regular.inj
    have h := v.secondSmall.1
    rw [hs.2] at h
    exact h.symm.trans v.pair.smallSecond.1
  have he : fullSlots I b = I.roomAtBirth b := by
    simp only [fullSlots,v.pair.smallSecond.1,if_neg (not_lt_of_ge v.pair.smallSecond.2)]
  refine ⟨v.demand,v.smallDemand,?_⟩
  unfold Fits
  rw [he]
  refine ⟨v.later,?_⟩
  change I.size v.demand ≤ (I.roomAtBirth b).room
  rw [v.pair.birthRoom,← hx,← hy]
  exact v.fitsVirtual

/-- Discard one edge at most per contaminated virtual supply. The exact
warm-clock deletion charge plus the W/R/boundary injection gives the
joint two-pool bound. No E move is charged again as a new independent
interference term for the virtual supply. -/
theorem virtual_joint_clock_charge {Γ : Type*} [Fintype Γ] [DecidableEq A]
    (I : Input A) (hl : I.Legal) (hlabels : I.Distinct)
    (start stop : Γ → ℕ) (hsep : ∀ j k, j ≠ k → stop j ≤ start k ∨ stop k ≤ start j)
    (reserved : Finset A) (ls virtualSS : Finset (Clock I × Clock I)) (u : ℕ) (hu : I.extraCount I.n ≤ u)
    (hls : NoReuse I ls) (hss : NoReuse I virtualSS)
    (hL : ∀ b t, (b,t) ∈ ls → LargeRelease I b ∧ Eligible reserved true I t ∧
      ∃ a, SmallAt I t a ∧ Fits (fullSlots I) b (I.labelRequest t a))
    (hS : ∀ b t, (b,t) ∈ virtualSS → Eligible reserved false I t ∧ ∃ j, Nonempty (VirtualSS I (start j) (stop j) b t)) :
    let a := warmTotals (book (I.frame I.n))
    ls.card+virtualSS.card ≤ a.gain + (a.other+a.stopped) + u + Fintype.card Γ := by
  let bad (b : Clock I) := ∃ j, Nonempty (Contaminated I (start j) (stop j) b)
  let clean := virtualSS.filter (fun p => ¬ bad p.1)
  let dirty := virtualSS.filter fun p => bad p.1
  have hall : virtualSS.card = clean.card+dirty.card := by
    simpa [clean,dirty] using (Finset.filter_card_add_filter_neg_card_eq_card
      (s := virtualSS) (fun p => ¬ bad p.1)).symm
  have hclean : NoReuse I clean :=
    ⟨fun b t u ht hu' => hss.1 b t u (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hu').1,
      fun b c t hb hc => hss.2 b c t (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1⟩
  have hon (b t : Clock I) (h : (b,t) ∈ clean) : PairBirth I b ∧ Eligible reserved false I t ∧
      ∃ a, SmallAt I t a ∧ Fits (fullSlots I) b (I.labelRequest t a) := by
    obtain ⟨hv,hbad⟩ := Finset.mem_filter.mp h
    obtain ⟨hr,j,⟨v⟩⟩ := hS b t hv
    exact ⟨v.pair.pairBirth,hr,unpolluted_fits v (fun hb => hbad ⟨j,hb⟩)⟩
  have hx := joint_clock_comparison I hl hlabels reserved ls clean u hu hls hclean
    (fun b t h => ⟨(hL b t h).1,(hL b t h).2.1⟩)
    (fun b t h => ⟨(hon b t h).1,(hon b t h).2.1⟩)
    (fun b t h => (Finset.mem_union.mp h).elim (fun h => (hL b t h).2.2) (fun h => (hon b t h).2.2))
  let credit (p : {q // q ∈ dirty}) : Σ j, BadCompletion I (start j) (stop j) :=
    ⟨Classical.choose (Finset.mem_filter.mp p.property).2,
      ⟨p.val.1,Classical.choose_spec (Finset.mem_filter.mp p.property).2⟩⟩
  have hinj : Function.Injective credit := by
    rintro ⟨⟨b,t⟩,hp⟩ ⟨⟨c,v⟩,hq⟩ he
    have hb : b = c := congrArg (fun w => w.2.val) he
    subst c
    have ht := hss.1 b t v (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
    exact Subtype.ext (Prod.ext rfl ht)
  have hcount : dirty.card ≤ ∑ j, Fintype.card (BadCompletion I (start j) (stop j)) := by
    have h := Fintype.card_le_of_injective credit hinj
    simpa only [Fintype.card_coe,Fintype.card_sigma] using h
  have hp := calendar_contamination_book I hl start stop hsep
  dsimp only at hp ⊢
  omega

end BFAsymptotic.WarmClock
