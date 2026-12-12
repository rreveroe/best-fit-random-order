import BFAsymptotic.WarmMaskedBlockMean

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*} {m u s : ℕ}

/-- Actual SS births with both seeds within the fixed block. This count
replays the policy, not the padded record. -/
def blockCompletions (I : Input A) (start stop : ℕ) : Finset (Clock I) :=
  Finset.univ.filter (fun t => t.val < stop ∧ BlockPair I start t)

namespace CausalPolicy

theorem masked_block_birth_count (P : CausalPolicy A m u) (initial : State) (size : A → ℝ)
    (start stop : ℕ) (pos : Fin s ↪ Fin m) (base : Fin m → A)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i) (w : Fin s → Small size) :
    (blockCompletions (P.run initial size (patch size pos base w)) start stop).card ≤ s := by
  let I := P.run initial size (patch size pos base w)
  let R := blockCompletions I start stop
  let c (j : Fin s) : Clock I := P.calendar (.inl (pos j))
  have hr (t : ↥R) : ∃ j, c j = t.val := by
    obtain ⟨ht, ⟨p⟩⟩ := (Finset.mem_filter.mp t.property).2
    obtain ⟨i,hi,hv⟩ := P.regular_only initial size (patch size pos base w) t.val p.secondLabel p.smallSecond.1
    have hin : start ≤ t.val.val := p.inBlock.trans p.ordered.le
    have hpos : ∃ j, pos j = i := by
      by_contra hn
      have hb : size (base i) ≤ 1/2 := by
        have hh := p.smallSecond.2
        change size p.secondLabel ≤ 1/2 at hh
        rw [← hv,patch,dif_neg hn] at hh
        exact hh
      exact hn (hmask i (by rw [hi]; exact hin) (by rw [hi]; exact ht) hb)
    obtain ⟨j,rfl⟩ := hpos
    exact ⟨j,hi⟩
  let j (t : ↥R) := Classical.choose (hr t)
  have hinj : Function.Injective j := by
    intro t v h
    exact Subtype.ext ((Classical.choose_spec (hr t)).symm.trans
      ((congrArg c h).trans (Classical.choose_spec (hr v))))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective j hinj

/-- Conditional *independent* block calculation after fixing the actual
pre-block history, a small mask and the intervening large labels. The
number of true SS births is unpadded; only the numbered comparison
arrays contain padding. There is no assumption about distribution
conditional on the birth count. -/
theorem masked_actual_block_mean [Fintype A] (P : CausalPolicy A m u) (initial : State) (size : A → ℝ)
    (hpos : ∀ a, 0 < size a) (reserved : A → Prop) (start stop : ℕ)
    (pos : Fin s ↪ Fin m) (base : Fin m → A) (fallback : Small size)
    (hmask : ∀ i, start ≤ (P.calendar (.inl i)).val → (P.calendar (.inl i)).val < stop →
      size (base i) ≤ 1/2 → ∃ j, pos j = i)
    {g k : ℕ} (hg : 0 < g)
    (e : (Fin k → Small size) ≃ (Fin (s/g+1) → Fin g → Small size × Small size)) :
    letI : Nonempty (Small size) := ⟨fallback⟩
    let C (w : Fin s → Small size) := (blockCompletions (P.run initial size (patch size pos base w)) start stop).card
    let want := maskedSelector P initial size start pos base fallback
    let R (w : (Fin s → Small size) × (Fin k → Small size)) :=
      e (PredictableTrials.observe want (fun l a => l ++ [a]) [] s k w.1 w.2)
    ssKappa (fun a : Small size => size a.val) (fun a => reserved a.val)*
      ((uniformLaw (Small size)).iid s).average (fun w => (C w:ℝ)) ≤
      (uniformLaw ((Fin s → Small size) × (Fin k → Small size))).average
        (fun w => realizedInterfaces g (C w.1) (numberedMatch (fun a => size a.val) (fun a => reserved a.val) (R w))) +
      2*(g:ℝ)+25*(s/g:ℕ)*Real.sqrt (g:ℝ) := by
  letI : Nonempty (Small size) := ⟨fallback⟩
  dsimp only
  let C (w : Fin s → Small size) := (blockCompletions (P.run initial size (patch size pos base w)) start stop).card
  have hC (w : Fin s → Small size) : C w/g-1 ≤ s/g :=
    (Nat.sub_le ..).trans (Nat.div_le_div_right (P.masked_block_birth_count initial size start stop pos base hmask w))
  exact ss_calendar_observe (fun a : Small size => size a.val) (fun a => reserved a.val) (fun a => ⟨hpos a.val,a.property⟩)
    hg C hC e (maskedSelector P initial size start pos base fallback) (fun l a => l ++ [a]) []

end CausalPolicy
end
end BFAsymptotic.WarmClock
