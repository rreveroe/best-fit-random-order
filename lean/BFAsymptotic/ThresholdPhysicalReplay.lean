import BFAsymptotic.ThresholdCoreClock

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- The physical interval is the true subword of the full shared BF
trajectory, not a word formed by independently sampling a suffix. -/
theorem physical_interval_replay (I : Instance) (π : Order I) {a b : ℕ} (hab : a ≤ b) :
    stateAfter I π b = runFrom (stateAfter I π a)
      ((((List.finRange I.n).take b).drop a).map (I.size ∘ π)) := by
  have ht : (word I π).take b = (word I π).take a ++ (((word I π).take b).drop a) := by
    conv_lhs => rw [← List.take_append_drop a ((word I π).take b),List.take_take,Nat.min_eq_left hab]
  have hword : word I π = (List.finRange I.n).map π := by
    simp only [word,List.finRange,List.map_ofFn,Function.comp_def]
  unfold stateAfter
  rw [ht,List.map_append,runFrom_append,hword]
  simp only [← List.map_take,← List.map_drop,List.map_map]

theorem state_eq_outside (I : Instance) (π η : Order I) (a : ℕ)
    (he : ∀ i : Label I, i.val < a → π i = η i) : stateAfter I π a = stateAfter I η a := by
  unfold stateAfter
  congr 1
  apply List.ext_getElem (by simp [word])
  intro i hπ hη
  simp only [List.length_map,List.length_take,word,List.length_ofFn,Nat.lt_min] at hπ hη
  simp only [List.getElem_map,List.getElem_take,word,List.getElem_ofFn]
  rw [he ⟨i,hπ.2⟩ hπ.1]

namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

theorem remainingSites_mem (a : ℕ) (i : Label I) : i ∈ remainingSites I t ρ a ↔ i ∈ coreSites I t ρ ∧ cut I t ρ a ≤ i.val := by
  unfold remainingSites future
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact ⟨site_mem I t ρ j,Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Finset.mem_filter.mp hj).2 ((cut_site I t ρ a j).mp h))⟩
  · rintro ⟨hC,ha⟩
    have h : i ∈ Set.range (site I t ρ) := by rw [site,Finset.range_orderEmbOfFin]; exact hC
    obtain ⟨j,rfl⟩ := h
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge ha ((cut_site I t ρ a j).mpr h))⟩,rfl⟩

def blockWindow (a b : ℕ) (hab : a < b) (hb : b ≤ N I t ρ) (π : CoreFiber I t ρ) :
    RealBlockWindow I t (remainingSites I t ρ a) π.val where
  positions := physicalInterval I t ρ a b
  increasing := physicalInterval_sorted I t ρ a b
  ordinary := intervalSites I t ρ a b
  ordinary_pos := by
    unfold intervalSites
    rw [Finset.card_map,interval_card I t ρ hab.le hb]
    omega
  ordinary_subset := fun i hi => by
    obtain ⟨hC,hp⟩ := (mem_intervalSites I t ρ a b i).mp hi
    exact (remainingSites_mem I t ρ a i).mpr ⟨hC,((mem_physicalInterval I t ρ a b i).mp hp).1⟩
  ordinary_mem := fun i hi => (mem_intervalSites I t ρ a b i).mp hi |>.2
  relevant := fun i hp hT => (mem_intervalSites I t ρ a b i).mpr ⟨((remainingSites_mem I t ρ a i).mp hT).1,hp⟩
  unexposedCore := fun i hi => (core_type_fixed I t ρ π i).mpr (((remainingSites_mem I t ρ a i).mp hi).1)
  exposedFiller := fun i hp hi => le_of_not_gt (fun hf => hi ((mem_intervalSites I t ρ a b i).mpr ⟨(core_type_fixed I t ρ π i).mp hf,hp⟩))

theorem physical_block_replay (π : CoreFiber I t ρ) (a b : ℕ) (hab : a ≤ b) :
    stateAfter I π.val (cut I t ρ b) = runFrom (stateAfter I π.val (cut I t ρ a))
      ((physicalInterval I t ρ a b).map (I.size ∘ π.val)) := physical_interval_replay I π.val (cut_mono I t ρ hab)

/-- The actual prefix state (and thus the high/low choice) is constant
on this fixed calendar head, before any wider-band permutations. -/
theorem same_physical_head (π : CoreFiber I t ρ) (a : ℕ) (η : FrozenOutside (remainingSites I t ρ a) π.val) :
    stateAfter I η.val (cut I t ρ a) = stateAfter I π.val (cut I t ρ a) :=
  state_eq_outside I η.val π.val _ (fun i hi => η.property i (fun h =>
    Nat.not_lt_of_ge ((remainingSites_mem I t ρ a i).mp h).2 hi))

end CoreCalendar
end
end BFAsymptotic
