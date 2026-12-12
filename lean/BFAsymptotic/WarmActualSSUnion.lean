import BFAsymptotic.WarmActualSSInterface

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*}

private theorem disjoint_bands {j l g x : ℕ} (h : j ≠ l)
    (hj : j*g ≤ x ∧ x < (j+1)*g) (hl : l*g ≤ x ∧ x < (l+1)*g) : False := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (not_le_of_gt hj.2) ((Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)).trans hl.1)
  · exact (not_le_of_gt hl.2) ((Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)).trans hj.1)

/-- Each realized numbered interface contributes virtual edges in the
same actual clock. Distinct interfaces have disjoint birth ranks and
disjoint request ranks; all the requests still exclude the LS reserve. -/
theorem CausalPolicy.actual_ss_block_edges [Fintype A] {m u s g N : ℕ} (P : CausalPolicy A m u) (initial : State)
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
    ∃ E : Finset (Clock I × Clock I), NoReuse I E ∧
      realizedInterfaces g C (numberedMatch (fun a => size a.val) (fun a => a.val ∈ reserved) records) ≤ (E.card:ℝ) ∧
      ∀ b t, (b,t) ∈ E → start ≤ b.val ∧ b.val < stop ∧ start ≤ t.val ∧ t.val < stop ∧
        Eligible reserved false I t ∧ Nonempty (VirtualSS I start stop b t) := by
  dsimp only
  let I := P.run initial size (patch size pos base w)
  let C := (blockCompletions I start stop).card
  let obs := PredictableTrials.observe (maskedSelector P initial size start pos base fallback) (fun l a => l++[a]) [] s _ w pad
  let records := chronologicalGroups (Small size) N g obs
  let Z := Finset.univ.filter (fun j : Fin N => j.val < C/g-1)
  have hpaths (j : Fin N) (hj : j ∈ Z) : ∃ F : Finset (Clock I × Clock I), NoReuse I F ∧
      numberedMatch (fun a => size a.val) (fun a => a.val ∈ reserved) records j ≤ F.card ∧
      ∀ b t, (b,t) ∈ F → start ≤ b.val ∧ b.val < stop ∧ start ≤ t.val ∧ t.val < stop ∧
        Eligible reserved false I t ∧ Nonempty (VirtualSS I start stop b t) ∧
        (j.val*g ≤ (blockCompletions I start b.val).card ∧ (blockCompletions I start b.val).card < (j.val+1)*g) ∧
        ((j.val+1)*(2*g) ≤ (recordedBefore I start t.val).card ∧ (recordedBefore I start t.val).card < (j.val+2)*(2*g)) := by
    have hj' : j.val+2 ≤ C/g := by have := (Finset.mem_filter.mp hj).2; omega
    have hfit : (j.val+2)*g ≤ C := (Nat.mul_le_mul_right g hj').trans (Nat.div_mul_le_self C g)
    obtain ⟨S,hS,hT,hRank,hNeed,hInside⟩ := P.actual_numbered_ss_interface initial size hI hA start stop pos hm base fallback w pad hmask hin j hfit
    obtain ⟨F,hM,hNo,hEdge,hEnds⟩ := S.match_on_clock reserved
    change S.supplyWord = records j.castSucc at hS
    change S.requestWord = flattenGroup (Small size) g (records j.succ) at hT
    refine ⟨F,hNo,by
      unfold numberedMatch
      rw [← hS,← hT]
      exact_mod_cast hM,?_⟩
    intro b t h
    obtain ⟨he,⟨v⟩⟩ := hEdge b t h
    obtain ⟨⟨l,hl⟩,⟨i,hi⟩⟩ := hEnds b t h
    obtain ⟨hI₁,hI₂⟩ := hInside i
    refine ⟨v.pair.inBlock.trans v.pair.ordered.le,v.completeInBlock,hi ▸ hI₁,hi ▸ hI₂,he,⟨v⟩,?_,?_⟩
    · rw [← hl,hRank,Nat.add_mul,one_mul]
      have hh := l.isLt
      omega
    · rw [← hi,hNeed]
      have hd₁ := (demandCoord g i).1.isLt
      have hd₂ := (demandCoord g i).2.isLt
      rw [show (j.val+1)*(2*g) = 2*((j.val+1)*g) by ring,
        show (j.val+2)*(2*g) = 2*((j.val+1)*g)+2*g by ring]
      omega
  choose F hNo hM hProp using fun j : ↥Z => hpaths j.val j.property
  let E := (Finset.univ : Finset ↥Z).biUnion F
  have hS (j l : ↥Z) (h : j ≠ l) {b t b' t' : Clock I}
      (he : (b,t) ∈ F j) (hf : (b',t') ∈ F l) : b ≠ b' ∧ t ≠ t' := by
    have hn : j.val.val ≠ l.val.val := fun hv => h (Subtype.ext (Fin.ext hv))
    have hj := (hProp j b t he).2.2.2.2.2.2
    have hl := (hProp l b' t' hf).2.2.2.2.2.2
    refine ⟨?_,?_⟩
    · intro hb
      subst b'
      exact disjoint_bands hn hj.1 hl.1
    · intro ht
      subst t'
      exact disjoint_bands (show j.val.val+1 ≠ l.val.val+1 by omega) hj.2 hl.2
  have hd : (Finset.univ : Finset ↥Z).toSet.PairwiseDisjoint F := by
    intro j _ l _ hjl
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (hS j l hjl hp hq).1 rfl
  have he : NoReuse I E := by
    constructor
    · intro b t r hb hr
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hr
      by_cases H : j = l
      · subst l; exact (hNo j).1 b t r hj hl
      · exact False.elim ((hS j l H hj hl).1 rfl)
    · intro b c t hb hc
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨l,_,hl⟩ := Finset.mem_biUnion.mp hc
      by_cases H : j = l
      · subst l; exact (hNo j).2 b c t hj hl
      · exact False.elim ((hS j l H hj hl).2 rfl)
  refine ⟨E,he,?_,?_⟩
  · unfold realizedInterfaces
    rw [← Finset.sum_coe_sort Z,Finset.card_biUnion hd,Nat.cast_sum]
    exact Finset.sum_le_sum (fun j _ => hM j)
  · intro b t ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,_⟩ := hProp j b t hj
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩

end
end BFAsymptotic.WarmClock
