import BFAbsolute.Rank78.Base

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

def largeLabels (I : Instance) : Finset (Label I) := Finset.univ.filter (fun i => 1 / 2 < I.size i)

def markedLabels (I : Instance) : Finset (Label I) := by
  classical
  exact Finset.univ.filter (fun i => IsMarked (I.size i))

theorem largeLabels_card_le (I : Instance) : (largeLabels I).card ≤ opt I := by
  classical
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  have hinj : Set.InjOn f (largeLabels I : Set (Label I)) := by
    intro a ha b hb he
    by_contra! hne
    have hsize_a := (Finset.mem_filter.mp ha).2
    have hsize_b := (Finset.mem_filter.mp hb).2
    have hs : ({a,b} : Finset (Label I)) ⊆ Finset.univ.filter (fun i => f i = f b) := by
      intro j hj
      obtain rfl | rfl : j = a ∨ j = b := by simpa using hj
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hs' := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hs (fun i _ _ => (I.size_pos i).le)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hs'
    have hf' := hf (f b)
    change (∑ i : Label I with f i = f b, I.size i) ≤ 1 at hf'
    linarith
  have h := Finset.card_image_of_injOn hinj
  rw [← h]
  simpa using Finset.card_le_univ ((largeLabels I).image f)

theorem sum_units_eq_counts (I : Instance) :
    (∑ a : Label I, units I a) = 2 * (largeLabels I).card + (markedLabels I).card := by
  classical
  have hi (a : Label I) : units I a = (if a ∈ largeLabels I then 2 else 0) +
      (if a ∈ markedLabels I then 1 else 0) := by
    unfold largeLabels markedLabels
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsMarked]
    change priceUnits (1 / 4) (I.size a) = _
    unfold priceUnits
    by_cases hsmall : I.size a ≤ 1 / 4
    · have hhalf : I.size a ≤ 1 / 2 := by linarith only [hsmall]
      rw [if_pos hsmall, if_neg (not_lt_of_ge hhalf), if_neg (fun h => (not_lt_of_ge hsmall) h.1)]
    · by_cases hhalf : I.size a ≤ 1 / 2
      · rw [if_neg hsmall, if_pos hhalf, if_neg (not_lt_of_ge hhalf), if_pos ⟨lt_of_not_ge hsmall, hhalf⟩]
      · rw [if_neg hsmall, if_neg hhalf, if_pos (lt_of_not_ge hhalf), if_neg (fun h => hhalf h.2)]
  simp only [hi, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, Nat.mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm, Nat.one_mul]

/-- There are sufficient ranked marked labels for any window schedule of
length at most `opt I - D I`, uniformly over the real input. -/
theorem opt_sub_D_le_marked (I : Instance) : opt I - D I ≤ (markedLabels I).card := by
  have hp := sum_units_add_D I
  rw [sum_units_eq_counts] at hp
  have hl := largeLabels_card_le I
  omega

end

end BFAbsolute.Rank78
