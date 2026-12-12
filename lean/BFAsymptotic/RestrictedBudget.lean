import BFShared.Opt

namespace BFAsymptotic
open BFShared

/-- Each large item occupies two of the three allowed count places. Capacity
already forbids two large items, and the count cap enforces the remaining
restrictions. It is not a surrogate for the physical capacity constraint. -/
noncomputable def countWeight (x : ℝ) : ℕ := if 1 / 2 < x then 2 else 1

noncomputable section

/-- Restriction to a labelled subset, including the empty subset. Unselected
labels receive `none`, preserving the type of labels of the original instance. -/
def RestrictedFeasible (I : Instance) (J : Finset (Label I)) (b : ℕ) : Prop :=
  ∃ f : Label I → Option (Fin b),
    (∀ i, (f i).isSome = true ↔ i ∈ J) ∧
    ∀ j, (∑ i with f i = some j, I.size i) ≤ 1 ∧
      (∑ i with f i = some j, countWeight (I.size i)) ≤ 3

private theorem countWeight_le_two (x : ℝ) : countWeight x ≤ 2 := by
  unfold countWeight
  split <;> decide

/-- The auxiliary weights encode exactly the two allowed shapes, not a
rounding of the physical size. The physical capacity condition stays separate. -/
theorem restricted_count_iff (I : Instance) (T : Finset (Label I)) :
    (∑ i ∈ T, countWeight (I.size i)) ≤ 3 ↔
      ((T.filter (fun i => 1 / 2 < I.size i)).card = 0 ∧ T.card ≤ 3) ∨
      ((T.filter (fun i => 1 / 2 < I.size i)).card = 1 ∧ T.card ≤ 2) := by
  classical
  have he (S : Finset (Label I)) : (∑ i ∈ S, countWeight (I.size i)) =
      S.card + (S.filter (fun i => 1 / 2 < I.size i)).card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hsub : a ∉ S.filter (fun i => 1 / 2 < I.size i) := fun h => ha (Finset.mem_filter.mp h).1
      rw [Finset.sum_insert ha, ih, Finset.filter_insert, Finset.card_insert_of_notMem ha]
      unfold countWeight
      by_cases hl : 1 / 2 < I.size a
      · simp only [if_pos hl, Finset.card_insert_of_notMem hsub]; omega
      · simp only [if_neg hl]; omega
  rw [he]
  have hg : (T.filter (fun i => 1 / 2 < I.size i)).card ≤ T.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  omega

private theorem restricted_singletons (I : Instance) (J : Finset (Label I)) :
    RestrictedFeasible I J I.n := by
  classical
  refine ⟨fun i => if i ∈ J then some i else none, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ J <;> simp [h]
  · intro j
    have he : (Finset.univ.filter (fun i : Label I => (if i ∈ J then some i else none) = some j)) =
        (if j ∈ J then {j} else ∅) := by
      ext i
      by_cases hi : i ∈ J <;> by_cases hj : j ∈ J <;> simp [hi, hj] <;> (intro h; subst i; contradiction)
    rw [he]
    by_cases h : j ∈ J
    · simpa [h] using And.intro (I.size_le_one j) ((countWeight_le_two (I.size j)).trans (by decide : 2 ≤ 3))
    · simp [h]

/-- Minimum restricted budget on a subset of the shared input. -/
def restrictedCost (I : Instance) (J : Finset (Label I)) : ℕ := by
  classical
  exact Nat.find ⟨I.n, restricted_singletons I J⟩

theorem restricted_cost_spec (I : Instance) (J : Finset (Label I)) :
    RestrictedFeasible I J (restrictedCost I J) ∧
      ∀ b, RestrictedFeasible I J b → restrictedCost I J ≤ b := by
  classical
  exact ⟨Nat.find_spec ⟨I.n, restricted_singletons I J⟩,
    fun _ hb => Nat.find_min' ⟨I.n, restricted_singletons I J⟩ hb⟩

/-- U1-DEF: the empty set of retained labels needs zero boxes. -/
theorem restricted_cost_empty (I : Instance) : restrictedCost I ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (restricted_cost_spec I ∅).2 0
  exact ⟨fun _ => none, by simp, fun j => Fin.elim0 j⟩

private theorem countWeight_quarter_lt (x : ℝ) (hx : 1/4 < x) : (countWeight x : ℝ) / 4 < x := by
  by_cases hh : 1 / 2 < x
  · have he : (2 : ℝ) / 4 = 1 / 2 := by
      have ha : (4 : ℝ) ≠ 0 := by exact_mod_cast (show (4 : ℕ) ≠ 0 from by decide)
      have hb : (2 : ℝ) ≠ 0 := by exact_mod_cast (show (2 : ℕ) ≠ 0 from by decide)
      apply (div_eq_div_iff ha hb).2
      exact_mod_cast (show (2 : ℕ) * 2 = 1 * 4 from by decide)
    simpa only [countWeight, if_pos hh, Nat.cast_ofNat, he] using hh
  · simpa only [countWeight, if_neg hh, Nat.cast_one] using hx

/-- U5-QUARTER: the restricted-cost budget of any subset lying strictly above
one quarter is no more than the unrestricted OPT of the full shared input. -/
theorem quarter_core_restricted_cost_le_opt (I : Instance) (J : Finset (Label I))
    (hJ : ∀ i ∈ J, 1 / 4 < I.size i) : restrictedCost I J ≤ opt I := by
  classical
  apply (restricted_cost_spec I J).2
  obtain ⟨g, hg⟩ := (opt_spec I).2.1
  let f (i : Label I) : Option (Fin (opt I)) := if i ∈ J then some (g i) else none
  refine ⟨f, fun i => ?_, fun j => ?_⟩
  · by_cases hi : i ∈ J <;> simp [f, hi]
  · let row := Finset.univ.filter fun i : Label I => f i = some j
    change (∑ i ∈ row, I.size i) ≤ 1 ∧ (∑ i ∈ row, countWeight (I.size i)) ≤ 3
    have inrow (i : Label I) (hi : i ∈ row) : i ∈ J ∧ g i = j := by
      have hf : f i = some j := (Finset.mem_filter.mp hi).2
      by_cases hm : i ∈ J
      · exact ⟨hm, by simpa [f, hm] using hf⟩
      · simp [f, hm] at hf
    have vol : (∑ i ∈ row, I.size i) ≤ 1 := by
      refine le_trans ?_ (hg j)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun i hi => Finset.mem_filter.mpr ⟨by simp, (inrow i hi).2⟩
      · exact fun i _ _ => (I.size_pos i).le
    refine ⟨vol, ?_⟩
    by_cases he : row = ∅
    · simp [he]
    have hs : (∑ i ∈ row, (countWeight (I.size i) : ℝ) / 4) < ∑ i ∈ row, I.size i :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr he)
        (fun i hi => countWeight_quarter_lt _ (hJ i (inrow i hi).1))
    have ha : (0 : ℝ) < 4 := by exact_mod_cast (show (0 : ℕ) < 4 from by decide)
    have hn : ((∑ i ∈ row, countWeight (I.size i) : ℕ) : ℝ) < 4 := by
      have hdiv (T : Finset (Label I)) :
          (∑ i ∈ T, (countWeight (I.size i) : ℝ) / 4) =
            (∑ i ∈ T, (countWeight (I.size i) : ℝ)) / 4 := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih => simp only [Finset.sum_insert ha, ih, add_div]
      rw [hdiv row] at hs
      have cast_sum (T : Finset (Label I)) :
          ((∑ i ∈ T, countWeight (I.size i) : ℕ) : ℝ) =
            ∑ i ∈ T, (countWeight (I.size i) : ℝ) := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih => simp only [Finset.sum_insert ha, Nat.cast_add, ih]
      rw [cast_sum row]
      simpa only [one_mul] using (div_lt_iff₀ ha).mp (hs.trans_le vol)
    have hn' : (∑ i ∈ row, countWeight (I.size i)) < 4 := by exact_mod_cast hn
    omega

end
end BFAsymptotic
