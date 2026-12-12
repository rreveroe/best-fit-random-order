import BFAsymptotic.WarmActualSSUnion

namespace BFAsymptotic.WarmClock
open WarmLogged WarmSlots
open scoped Classical

noncomputable section
variable {A Γ : Type*} [DecidableEq A] [Fintype Γ]

/-- Join the comparisons from disjoint deterministic blocks, then charge
one graph together with the reserved LS matching. No SS demand is an LS
partner; contaminated SS births are removed by the existing injection. -/
theorem calendar_virtual_matches_charged (I : Input A) (hl : I.Legal) (hd : I.Distinct)
    (start stop : Γ → ℕ) (hsep : ∀ i j, i ≠ j → stop i ≤ start j ∨ stop j ≤ start i)
    (reserved : Finset A) (ls : Finset (Clock I × Clock I)) (u : ℕ) (hu : I.extraCount I.n ≤ u)
    (hls : NoReuse I ls)
    (hL : ∀ b t, (b,t) ∈ ls → LargeRelease I b ∧ Eligible reserved true I t ∧
      ∃ a, SmallAt I t a ∧ Fits (fullSlots I) b (I.labelRequest t a))
    (E : Γ → Finset (Clock I × Clock I)) (hE : ∀ j, NoReuse I (E j))
    (hv : ∀ j b t, (b,t) ∈ E j → start j ≤ b.val ∧ b.val < stop j ∧ start j ≤ t.val ∧ t.val < stop j ∧
      Eligible reserved false I t ∧ Nonempty (VirtualSS I (start j) (stop j) b t)) :
    let a := warmTotals (book (I.frame I.n))
    ls.card+(∑ j, (E j).card) ≤ a.gain+(a.other+a.stopped)+u+Fintype.card Γ := by
  let Q := Finset.univ.biUnion E
  have hdisj (i j : Γ) (h : i ≠ j) {b t b' t' : Clock I} (h₁ : (b,t) ∈ E i) (h₂ : (b',t') ∈ E j) :
      b ≠ b' ∧ t ≠ t' := by
    obtain ⟨h₁b,h₁B,h₁t,h₁T,_,_⟩ := hv i b t h₁
    obtain ⟨h₂b,h₂B,h₂t,h₂T,_,_⟩ := hv j b' t' h₂
    rcases hsep i j h with ha | ha
    · exact ⟨ne_of_lt (h₁B.trans_le (ha.trans h₂b)),ne_of_lt (h₁T.trans_le (ha.trans h₂t))⟩
    · exact ⟨ne_of_gt (h₂B.trans_le (ha.trans h₁b)),ne_of_gt (h₂T.trans_le (ha.trans h₁t))⟩
  have hQ : NoReuse I Q := by
    constructor
    · intro b t r hb hr
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
      by_cases h : i = j
      · subst j; exact (hE i).1 b t r hi hj
      · exact False.elim ((hdisj i j h hi hj).1 rfl)
    · intro b c t hb hc
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hc
      by_cases h : i = j
      · subst j; exact (hE i).2 b c t hi hj
      · exact False.elim ((hdisj i j h hi hj).2 rfl)
  have hQcard : Q.card = ∑ j, (E j).card := by
    apply Finset.card_biUnion
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact (hdisj i j h hi hj).1 rfl
  have hx := virtual_joint_clock_charge I hl hd start stop hsep reserved ls Q u hu hls hQ hL (by
    intro b t ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
    exact ⟨(hv j b t hj).2.2.2.2.1,j,(hv j b t hj).2.2.2.2.2⟩)
  simpa only [hQcard] using hx

end
end BFAsymptotic.WarmClock
