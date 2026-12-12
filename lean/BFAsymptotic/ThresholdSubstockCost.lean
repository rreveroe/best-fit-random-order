import BFAsymptotic.ThresholdRestrictedSubstock

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Reindex a labelled substock without changing its restricted packing
cost, on every selected subset. Unselected labels receive none. -/
theorem restrictedCost_map_exact (I : Instance) {n : ℕ} (hn : 0 < n) (e : Fin n ↪ Label I) (R : Finset (Fin n)) :
    restrictedCost (substockInstance I hn e) R = restrictedCost I (R.map e) := by
  let J := substockInstance I hn e
  have rows (f : Label I → Option (Fin (restrictedCost I (R.map e))))
      (hf : ∀ i, (f i).isSome = true ↔ i ∈ R.map e) (j : Fin (restrictedCost I (R.map e))) :
      (Finset.univ.filter (fun a : Fin n => f (e a) = some j)).map e = Finset.univ.filter (fun a => f a = some j) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro h
      have ha := (Finset.mem_filter.mp h).2
      have hw := (hf a).mp (by simp only [ha,Option.isSome_some])
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,rfl⟩
  apply le_antisymm
  · obtain ⟨f,hf,h⟩ := (restricted_cost_spec I (R.map e)).1
    apply (restricted_cost_spec J R).2
    refine ⟨fun i => f (e i),fun i => ?_,fun j => ?_⟩
    · rw [hf]
      constructor
      · intro he
        obtain ⟨x,hx,hxe⟩ := Finset.mem_map.mp he
        exact (e.injective hxe) ▸ hx
      · exact Finset.mem_map_of_mem e
    · have h₁ : (∑ i with f (e i) = some j, J.size i) = ∑ a with f a = some j, I.size a := by
        change (∑ i with f (e i) = some j, I.size (e i)) = _
        rw [← Finset.sum_map (Finset.univ.filter (fun i : Fin n => f (e i) = some j)) e I.size,rows f hf]
      have h₂ : (∑ i with f (e i) = some j, countWeight (J.size i)) = ∑ a with f a = some j, countWeight (I.size a) := by
        change (∑ i with f (e i) = some j, countWeight (I.size (e i))) = _
        rw [← Finset.sum_map (Finset.univ.filter (fun i : Fin n => f (e i) = some j)) e (fun a => countWeight (I.size a)),rows f hf]
      exact ⟨h₁.trans_le (h j).1,h₂.trans_le (h j).2⟩
  · obtain ⟨f,hf,h⟩ := (restricted_cost_spec J R).1
    apply (restricted_cost_spec I (R.map e)).2
    let g (a : Label I) := if ha : ∃ i, e i = a then f (Classical.choose ha) else none
    have ge (i : Fin n) : g (e i) = f i := by
      let H : ∃ j, e j = e i := ⟨i,rfl⟩
      simp only [g,dif_pos H,e.injective (Classical.choose_spec H)]
    refine ⟨g,fun a => ?_,fun j => ?_⟩
    · by_cases ha : ∃ i, e i = a
      · obtain ⟨i,rfl⟩ := ha
        rw [ge,hf]
        exact ⟨Finset.mem_map_of_mem e,fun hm => by
          obtain ⟨k,hk,he⟩ := Finset.mem_map.mp hm
          exact e.injective he ▸ hk⟩
      · exact ⟨fun H => by simp [g,ha] at H,fun H => by
          obtain ⟨i,_,hi⟩ := Finset.mem_map.mp H
          exact (ha ⟨i,hi⟩).elim⟩
    · have H : (Finset.univ.filter (fun i : Fin n => f i = some j)).map e = Finset.univ.filter (fun a => g a = some j) := by
        ext a
        constructor
        · intro hi
          obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ge i).trans (Finset.mem_filter.mp hi').2⟩
        · intro ha
          have H := (Finset.mem_filter.mp ha).2
          by_cases hh : ∃ i, e i=a
          · obtain ⟨i,rfl⟩ := hh
            rw [ge] at H
            exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,rfl⟩
          · simp [g,hh] at H
      rw [← H,Finset.sum_map,Finset.sum_map]
      exact h j

end
end BFAsymptotic
