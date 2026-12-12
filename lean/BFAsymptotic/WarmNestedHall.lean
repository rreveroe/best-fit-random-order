import BFAsymptotic.WarmFiniteMax
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

variable {S D : Type*} [Fintype S] [Fintype D]

/-- Match a subcollection of demand labels by an injection into the
slots. Equality of a demand size and a slot's room is allowed. -/
def FitsSome (room : S → ℝ) (need : D → ℝ) (k : ℕ) : Prop :=
  ∃ U : Finset D, k ≤ U.card ∧ ∃ f : ↥U ↪ S, ∀ u : ↥U, need u.val ≤ room (f u)

noncomputable def nestedMatch (room : S → ℝ) (need : D → ℝ) : ℕ :=
  Nat.findGreatest (FitsSome room need) (Fintype.card D)

omit [Fintype S] in
theorem nestedMatch_le_demands (room : S → ℝ) (need : D → ℝ) :
    nestedMatch room need ≤ Fintype.card D := Nat.findGreatest_le _

/-- Nested Hall matching with exact threshold convention. The complement
of `need < z` includes every demand tied at z; its allowable slots are
`z ≤ room`, not `z < room`. -/
theorem nested_hall_at_demands (room : S → ℝ) (need : D → ℝ) (k : ℕ) (hk : k ≤ Fintype.card D)
    (hc : ∀ d : D, k ≤ ((Finset.univ : Finset S).filter (fun s => need d ≤ room s)).card +
                          ((Finset.univ : Finset D).filter (fun e => need e < need d)).card) :
    FitsSome room need k := by
  let p := Fintype.card D - k
  let choices (d : D) := ((Finset.univ : Finset S).filter (fun s => need d ≤ room s)).disjSum
    (Finset.univ : Finset (Fin p))
  have hall (U : Finset D) : U.card ≤ (U.biUnion choices).card := by
    by_cases h : U.Nonempty
    · obtain ⟨d,hd,hmin⟩ := Finset.exists_min_image U need h
      let low := (Finset.univ : Finset D).filter (fun a => need a < need d)
      have hsep : Disjoint U low := by
        rw [Finset.disjoint_left]
        intro x hx hs
        exact not_lt_of_ge (hmin x hx) (Finset.mem_filter.mp hs).2
      have hlow : U.card+low.card ≤ Fintype.card D := by
        rw [← Finset.card_union_of_disjoint hsep,← Finset.card_univ]
        exact Finset.card_le_card (Finset.subset_univ _)
      have hd' : (choices d).card ≤ (U.biUnion choices).card := Finset.card_le_card (fun x hx => Finset.mem_biUnion.mpr ⟨d,hd,hx⟩)
      have hcap := hc d
      change k ≤ _+low.card at hcap
      have hcount : (choices d).card = ((Finset.univ : Finset S).filter (fun s => need d ≤ room s)).card+p := by
        simp [choices,Finset.card_disjSum]
      change U.card ≤ _
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f,hinj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
  let U := (Finset.univ : Finset D).filter (fun d => ∃ s, f d = Sum.inl s)
  have hr (d : ↥U) : ∃ s, f d.val = Sum.inl s := (Finset.mem_filter.mp d.property).2
  let e (d : ↥U) := Classical.choose (hr d)
  have he (d : ↥U) : f d.val = Sum.inl (e d) := Classical.choose_spec (hr d)
  have hrest (d : {d : D // d ∉ U}) : ∃ j : Fin p, f d.val = Sum.inr j := by
    cases hh : f d.val with
    | inl s => exact (d.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,s,hh⟩)).elim
    | inr j => exact ⟨j,rfl⟩
  let e' (d : {d : D // d ∉ U}) := Classical.choose (hrest d)
  have he' (d : {d : D // d ∉ U}) : f d.val = Sum.inr (e' d) := Classical.choose_spec (hrest d)
  have hrestcard : Fintype.card {d : D // d ∉ U} ≤ p := by
    have hii : Function.Injective e' := fun a b h => Subtype.ext (hinj ((he' a).trans (by rw [h,← he' b])))
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e' hii
  have hcompl : Fintype.card {d : D // d ∉ U} = Fintype.card D - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hU : U.card ≤ Fintype.card D := by rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  refine ⟨U,by omega,⟨e,fun a b h => Subtype.ext (hinj ((he a).trans (by rw [h,←he b])))⟩,?_⟩
  intro d
  have hm := hf d.val
  rw [he d] at hm
  exact (Finset.mem_filter.mp ((Finset.inl_mem_disjSum ..).mp hm)).2

theorem nestedMatch_threshold_lower (room : S → ℝ) (need : D → ℝ) (k : ℕ) (hk : k ≤ Fintype.card D)
    (hc : ∀ z : ℝ, k ≤ ((Finset.univ : Finset S).filter (fun s => z ≤ room s)).card +
                          ((Finset.univ : Finset D).filter (fun d => need d < z)).card) :
    k ≤ nestedMatch room need :=
  Nat.le_findGreatest hk (nested_hall_at_demands room need k hk (fun d => hc (need d)))

omit [Fintype S] in
/-- The maximum used in the finite-average estimate is attained. -/
theorem nestedMatch_exists (room : S → ℝ) (need : D → ℝ) : FitsSome room need (nestedMatch room need) := by
  let impossible (x : ↥(∅ : Finset D)) : False := Finset.notMem_empty x.val x.property
  have hz : FitsSome room need 0 := ⟨∅,Nat.zero_le _,⟨fun x => (impossible x).elim,
    fun a _ _ => (impossible a).elim⟩,fun x => (impossible x).elim⟩
  exact Nat.findGreatest_spec (Nat.zero_le _) hz

end
end BFAsymptotic.WarmSampling
