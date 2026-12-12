import BFAsymptotic.TemplateSlots

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

def substockInstance (J : Instance) {h : ℕ} (hh : 0 < h) (e : Fin h ↪ Label J) : Instance :=
  ⟨h,hh,J.size ∘ e,fun _ => J.size_pos _,fun _ => J.size_le_one _⟩

/-- Restrict a real feasible bin assignment to an injective substock.
This does not compare online costs under deletion. -/
theorem substock_restricted_le (J : Instance) {h : ℕ} (hh : 0 < h) (e : Fin h ↪ Label J)
    (W : Finset (Label J)) (he : ∀ i, e i ∈ W) :
    restrictedCost (substockInstance J hh e) Finset.univ ≤ restrictedCost J W := by
  let L := substockInstance J hh e
  obtain ⟨f,hf,ho⟩ := (restricted_cost_spec J W).1
  apply (restricted_cost_spec L Finset.univ).2
  refine ⟨f ∘ e,fun i => ⟨fun _ => Finset.mem_univ _,fun _ => (hf _).mpr (he i)⟩,?_⟩
  intro j
  let R := (Finset.univ : Finset (Fin h)).filter (fun i => f (e i) = some j)
  let T := (Finset.univ : Finset (Label J)).filter (fun i => f i = some j)
  have hsub : R.map e ⊆ T := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  show (∑ i ∈ R, J.size (e i)) ≤ 1 ∧ (∑ i ∈ R, countWeight (J.size (e i))) ≤ 3
  constructor
  · rw [← Finset.sum_map R e J.size]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (J.size_pos i).le)).trans (ho j).1
  · rw [← Finset.sum_map R e (fun i => countWeight (J.size i))]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans (ho j).2

end
end BFAsymptotic
