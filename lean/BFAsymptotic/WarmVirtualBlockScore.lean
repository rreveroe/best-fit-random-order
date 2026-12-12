import BFAsymptotic.WarmSSCalendarClock

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*}

/-- The statistic transferred from the independent word to the actual
fixed composition. It is defined on the original clock with no padding
among its arguments. The previous numbered score is its lower bound. -/
def VirtualBlockEdges (I : Input A) (start stop : ℕ) (reserved : Finset A)
    (E : Finset (Clock I × Clock I)) : Prop :=
  NoReuse I E ∧ ∀ b t, (b,t) ∈ E → start ≤ b.val ∧ b.val < stop ∧ start ≤ t.val ∧ t.val < stop ∧
    Eligible reserved false I t ∧ Nonempty (VirtualSS I start stop b t)

private theorem VirtualBlockEdges.card_le_births {I : Input A} {start stop : ℕ} {reserved : Finset A}
    {E : Finset (Clock I × Clock I)} (h : VirtualBlockEdges I start stop reserved E) :
    E.card ≤ (blockCompletions I start stop).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · rintro ⟨b,t⟩ hp
    obtain ⟨_,_,_,_,_,⟨v⟩⟩ := h.2 b t hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.completeInBlock,⟨v.pair⟩⟩
  · rintro ⟨b,t⟩ hp ⟨c,r⟩ hq he
    change b = c at he
    subst c
    exact Prod.ext rfl (h.1.1 b t r hp hq)

def virtualBlockScore (I : Input A) (start stop : ℕ) (reserved : Finset A) : ℕ :=
  Nat.findGreatest (fun k => ∃ E : Finset (Clock I × Clock I), E.card = k ∧ VirtualBlockEdges I start stop reserved E)
    (blockCompletions I start stop).card

theorem virtual_score_le_births (I : Input A) (start stop : ℕ) (reserved : Finset A) :
    virtualBlockScore I start stop reserved ≤ (blockCompletions I start stop).card := Nat.findGreatest_le _

theorem virtual_score_witness (I : Input A) (start stop : ℕ) (reserved : Finset A) :
    ∃ E : Finset (Clock I × Clock I), E.card = virtualBlockScore I start stop reserved ∧ VirtualBlockEdges I start stop reserved E := by
  unfold virtualBlockScore
  apply Nat.findGreatest_spec (m := 0) (P := fun k => ∃ E : Finset (Clock I × Clock I),
    E.card = k ∧ VirtualBlockEdges I start stop reserved E) (Nat.zero_le _)
  refine ⟨∅,rfl,⟨⟨?_,?_⟩,?_⟩⟩
  all_goals simp

theorem VirtualBlockEdges.card_le_score {I : Input A} {start stop : ℕ} {reserved : Finset A}
    {E : Finset (Clock I × Clock I)} (h : VirtualBlockEdges I start stop reserved E) :
    E.card ≤ virtualBlockScore I start stop reserved :=
  Nat.le_findGreatest h.card_le_births ⟨E,rfl,h⟩

/-- The padded IID-array estimate can be lowered to a deterministic
function of the original input: for every padding, its realized
numbered score is at most the unpadded virtual matching score. -/
theorem CausalPolicy.numbered_gain_le_virtual_score [Fintype A] {m u s g N : ℕ} (P : CausalPolicy A m u) (initial : State)
    (size : A → ℝ) (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1)
    (start stop : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A)
    (fallback : Small size) (w : Fin s → Small size) (pad : Fin (((N+1)*g)*2) → Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    (hin : ∀ j, start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < stop)
    (reserved : Finset A) :
    let I := P.run initial size (patch size pos base w)
    let C := (blockCompletions I start stop).card
    let obs := PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s _ w pad
    let records := chronologicalGroups (Small size) N g obs
    realizedInterfaces g C (numberedMatch (fun a => size a.val) (fun a => a.val ∈ reserved) records) ≤
      (virtualBlockScore I start stop reserved:ℝ) := by
  obtain ⟨E,hNo,hG,hOn⟩ := P.actual_ss_block_edges initial size hI hA start stop pos hm base fallback w pad hmask hin reserved
  exact hG.trans (by exact_mod_cast (show VirtualBlockEdges _ _ _ _ E from ⟨hNo,hOn⟩).card_le_score)

/-- The masked independent block lower bound directly for the unpadded
clock statistic used in the calendar charge. No product-law or edge
witness appears as an assumption. -/
theorem CausalPolicy.masked_virtual_score_mean [Fintype A] {m u s g : ℕ} (P : CausalPolicy A m u)
    (initial : State) (size : A → ℝ) (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1)
    (start stop : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A) (fallback : Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    (hin : ∀ j, start ≤ (P.calendar (.inl (pos j))).val ∧ (P.calendar (.inl (pos j))).val < stop)
    (reserved : Finset A) (hg : 0 < g) :
    letI : Nonempty (Small size) := ⟨fallback⟩
    let p := (uniformLaw (Small size)).iid s
    let I (w : Fin s → Small size) := P.run initial size (patch size pos base w)
    ssKappa (fun a : Small size => size a.val) (fun a => a.val ∈ reserved) *
      p.average (fun w => ((blockCompletions (I w) start stop).card:ℝ)) ≤
      p.average (fun w => (virtualBlockScore (I w) start stop reserved:ℝ))+2*(g:ℝ)+25*(s/g:ℕ)*Real.sqrt (g:ℝ) := by
  letI : Nonempty (Small size) := ⟨fallback⟩
  let N := s/g
  let k := ((N+1)*g)*2
  let p := (uniformLaw (Small size)).iid s
  let q := uniformLaw ((Fin s → Small size) × (Fin k → Small size))
  let I (w : Fin s → Small size) := P.run initial size (patch size pos base w)
  let C (w : Fin s → Small size) := (blockCompletions (I w) start stop).card
  let M (v : (Fin s → Small size) × (Fin k → Small size)) :=
    let r := chronologicalGroups (Small size) N g
      (PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s k v.1 v.2)
    realizedInterfaces g (C v.1) (numberedMatch (fun a => size a.val) (fun a => a.val ∈ reserved) r)
  have h := P.masked_actual_block_mean initial size (fun a => (hA a).1) (fun a => a ∈ reserved)
    start stop pos base fallback hmask hg (chronologicalGroups (Small size) N g)
  change _ ≤ q.average M + 2*(g:ℝ) + 25*(N:ℝ)*Real.sqrt (g:ℝ) at h
  have hm' := finite_avg_mono q (fun v => P.numbered_gain_le_virtual_score initial size hI hA
    start stop pos hm base fallback v.1 v.2 hmask hin reserved)
  change q.average M ≤ _ at hm'
  have hq := average_uniform_word_product s k (fun v : (Fin s → Small size) × (Fin k → Small size) =>
    (virtualBlockScore (I v.1) start stop reserved:ℝ))
  change q.average M ≤ q.average (fun v => (virtualBlockScore (I v.1) start stop reserved:ℝ)) at hm'
  rw [hq] at hm'
  simp only [CycleLaw.average_const] at hm'
  change _ ≤ p.average (fun w => (virtualBlockScore (I w) start stop reserved:ℝ)) + 2*(g:ℝ) + 25*(N:ℝ)*Real.sqrt (g:ℝ)
  exact h.trans (add_le_add_right (add_le_add_right hm' _) _)

/-- Apply the joint charge to the unpadded statistics, producing the
virtual edges internally. -/
theorem calendar_scores_charged {Γ : Type*} [Fintype Γ] [DecidableEq A]
    (I : Input A) (hl : I.Legal) (hd : I.Distinct)
    (start stop : Γ → ℕ) (hsep : ∀ i j, i ≠ j → stop i ≤ start j ∨ stop j ≤ start i)
    (reserved : Finset A) (ls : Finset (Clock I × Clock I)) (u : ℕ) (hu : I.extraCount I.n ≤ u)
    (hls : NoReuse I ls)
    (hL : ∀ b t, (b,t) ∈ ls → LargeRelease I b ∧ Eligible reserved true I t ∧
      ∃ a, SmallAt I t a ∧ WarmSlots.Fits (fullSlots I) b (I.labelRequest t a)) :
    let a := warmTotals (WarmLogged.book (I.frame I.n))
    ls.card+(∑ j, virtualBlockScore I (start j) (stop j) reserved) ≤ a.gain+(a.other+a.stopped)+u+Fintype.card Γ := by
  choose E hcard he using fun j => virtual_score_witness I (start j) (stop j) reserved
  have h := calendar_virtual_matches_charged I hl hd start stop hsep reserved ls u hu hls hL E
    (fun j => (he j).1) (fun j => (he j).2)
  simpa only [hcard] using h

end
end BFAsymptotic.WarmClock
