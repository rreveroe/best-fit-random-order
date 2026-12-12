import BFShared

namespace BFAsymptotic
open BFShared

/-- The shared rule chooses an existing bin whose load is at least the load of
any specified feasible witness. Applies without assuming that the state was
reached from empty. An exact fit is a feasible witness. -/
theorem pick_at_least_witness (s : State) (x : ℝ) (i : Fin s.length)
    (hfit : s.get i + x ≤ 1) :
    ∃ j : Fin s.length, target s x = some j ∧ s.get j + x ≤ 1 ∧ s.get i ≤ s.get j := by
  cases hout : target s x with
  | none => exact False.elim ((not_le_of_gt ((target_eq_none_iff s x).mp hout i)) hfit)
  | some j =>
    have hmax := (target_eq_some_iff s x j).mp hout
    exact ⟨j, rfl, hmax.1, hmax.2.1 i hfit⟩

/-- U3-STEP: a feasible witness with residual at most `w` shields every
strictly wider residual (and prevents an opening) at this placement. -/
theorem shield_step (s : State) (x w : ℝ) (i : Fin s.length)
    (hfit : s.get i + x ≤ 1) (hw : 1 - s.get i ≤ w) :
    ∃ j : Fin s.length, target s x = some j ∧ 1 - s.get j ≤ w := by
  obtain ⟨j, hj, _, hload⟩ := pick_at_least_witness s x i hfit
  exact ⟨j, hj, (sub_le_sub_left hload 1).trans hw⟩

end BFAsymptotic
