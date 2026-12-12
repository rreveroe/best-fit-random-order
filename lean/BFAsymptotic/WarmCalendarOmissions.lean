import BFAsymptotic.WarmCalendarMeans
import BFAsymptotic.WarmPolicyPairs

namespace BFAsymptotic.WarmClock
open scoped Classical

noncomputable section
variable {A : Type*} {m u : ℕ}

/-- Every omission pays either its own tail arrival or a single fixed
boundary at the start of its completion's block. This does not charge
the first seed at every boundary through which it might persist. -/
theorem CausalPolicy.calendar_birth_omissions (P : CausalPolicy A m u) (H : ℕ) (hH : 0 < H)
    (initial : BFShared.State) (size : A → ℝ) (w : Fin m → A)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let I := P.run initial size w
    (allPairBirths I).card ≤
      (∑ j : Fin (m/H), (blockCompletions I (calendarStart P H j) (calendarStop P H j)).card) + m/H + m%H := by
  dsimp only
  let I := P.run initial size w
  let n := m/H
  let Q (j : Fin n) := blockCompletions I (calendarStart P H j) (calendarStop P H j)
  let D := allPairBirths I
  let V := Finset.univ.biUnion Q
  let E := D \ V
  have hl := P.run_legal initial size w hI hA
  have hv (j : Fin n) (b : Clock I) (hb : b ∈ Q j) :
      calendarStart P H j ≤ b.val ∧ b.val < calendarStop P H j ∧ PairBirth I b := by
    obtain ⟨hst,⟨p⟩⟩ := (Finset.mem_filter.mp hb).2
    exact ⟨p.inBlock.trans p.ordered.le,hst,p.pairBirth⟩
  have hVS : V ⊆ D := fun b hb => by
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hv j b h).2.2⟩
  have hV : V.card = ∑ j : Fin n, (Q j).card := by
    apply Finset.card_biUnion
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro b hb hc
    rcases full_calendar_separated P H i j h with h₀ | h₀
    · exact (not_lt_of_ge (h₀.trans (hv j b hc).1)) (hv i b hb).2.1
    · exact (not_lt_of_ge (h₀.trans (hv i b hb).1)) (hv j b hc).2.1
  have hPair (x : ↥E) : PairBirth I x.val := (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.property).1).2
  let p (x : ↥E) : PairCompletion I 0 x.val := Classical.choice (pairBirth_has_clock_record I hl (hPair x))
  have hregular (x : ↥E) : ∃ i : Fin m, P.calendar (.inl i) = x.val := by
    obtain ⟨i,hi,_⟩ := P.regular_only initial size w x.val (p x).secondLabel (p x).smallSecond.1
    exact ⟨i,hi⟩
  let pos (x : ↥E) := Classical.choose (hregular x)
  have hpos (x : ↥E) : P.calendar (.inl (pos x)) = x.val := Classical.choose_spec (hregular x)
  have htail : n*H+m%H = m := by simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div m H
  have hc (x : ↥E) (hx : (pos x).val < n*H) : (pos x).val/H < n := (Nat.div_lt_iff_lt_mul hH).2 hx
  have hcross (x : ↥E) (hx : (pos x).val < n*H) :
      let j : Fin n := ⟨(pos x).val/H,hc x hx⟩
      (p x).first.val < calendarStart P H j ∧ calendarStart P H j ≤ x.val.val := by
    dsimp only
    let j : Fin n := ⟨(pos x).val/H,hc x hx⟩
    have h₁ : calendarStart P H j ≤ x.val.val := by
      apply Nat.le_of_not_gt
      intro hh
      have he := (P.lt_regularCut (j.val*H) (pos x)).mp (by rw [hpos]; exact hh)
      exact (not_lt_of_ge (Nat.div_mul_le_self (pos x).val H)) he
    have h₂ : x.val.val < calendarStop P H j := by
      rw [← hpos]
      apply (P.lt_regularCut ((j.val+1)*H) (pos x)).mpr
      have hm := Nat.mod_lt (pos x).val hH
      have hs := Nat.mod_add_div (pos x).val H
      change (pos x).val < ((pos x).val/H+1)*H
      rw [Nat.add_mul,one_mul]
      rw [Nat.mul_comm H ((pos x).val/H)] at hs
      omega
    refine ⟨?_,h₁⟩
    by_contra hh
    have p' : PairCompletion I (calendarStart P H j) x.val :=
      { p x with inBlock := Nat.le_of_not_gt hh }
    exact (Finset.mem_sdiff.mp x.property).2 (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂,⟨p'⟩⟩⟩)
  let charge (x : ↥E) : Fin n ⊕ Fin (m%H) :=
    if hx : (pos x).val < n*H then .inl ⟨(pos x).val/H,hc x hx⟩ else
      .inr ⟨(pos x).val-n*H,by have := (pos x).isLt; omega⟩
  have hcInj : Function.Injective charge := by
    intro x y h
    unfold charge at h
    split at h <;> split at h
    · rename_i hx hy
      have he := Sum.inl.inj h
      have hh := hcross x hx
      have hh' := hcross y hy
      change (p x).first.val < calendarStart P H (⟨(pos x).val/H,hc x hx⟩ : Fin n) ∧ _ at hh
      change (p y).first.val < calendarStart P H (⟨(pos y).val/H,hc y hy⟩ : Fin n) ∧ _ at hh'
      rw [he] at hh
      exact Subtype.ext (crossing_pair_unique hl _ (p x) (p y) hh hh')
    · contradiction
    · contradiction
    · rename_i hx hy
      have he := congrArg (fun z : Fin (m%H) => z.val) (Sum.inr.inj h)
      have he' : pos x = pos y := Fin.ext (by change (pos x).val-n*H = (pos y).val-n*H at he; omega)
      exact Subtype.ext ((hpos x).symm.trans ((congrArg (fun i => P.calendar (.inl i)) he').trans (hpos y)))
  have hE : E.card ≤ n+m%H := by simpa [Fintype.card_sum] using Fintype.card_le_of_injective charge hcInj
  have hd : E.card+V.card = D.card := Finset.card_sdiff_add_card_eq_card hVS
  change D.card ≤ (∑ j : Fin n, (Q j).card) + n + m%H
  rw [← hV]
  omega

end
end BFAsymptotic.WarmClock
