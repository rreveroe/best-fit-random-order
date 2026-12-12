import Mathlib.Data.Real.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.MinMax
import Mathlib.Logic.Equiv.Defs

/-! Unit-capacity Best Fit, with stable bin indices in opening order. -/

namespace BFShared

structure Instance where
  n : ℕ
  n_pos : 0 < n
  size : Fin n → ℝ
  size_pos : ∀ i, 0 < size i
  size_le_one : ∀ i, size i ≤ 1

abbrev Label (I : Instance) := Fin I.n
abbrev Order (I : Instance) := Equiv.Perm (Label I)
abbrev State := List ℝ

/-- Filter in opening order. `List.argmax` retains the first of equal maxima. -/
noncomputable def target (s : State) (x : ℝ) : Option (Fin s.length) :=
  ((List.finRange s.length).filter (fun i => decide (s.get i + x ≤ 1))).argmax s.get

/-- In particular, an exact fit rules out opening a bin. -/
theorem target_eq_none_iff (s : State) (x : ℝ) :
    target s x = none ↔ ∀ i : Fin s.length, 1 < s.get i + x := by
  simp [target, List.filter_eq_nil_iff, not_le]

noncomputable def step (s : State) (x : ℝ) : State :=
  match target s x with
  | some i => s.set i.val (s.get i + x)
  | none => s ++ [x]

noncomputable def runFrom (s : State) (xs : List ℝ) : State := xs.foldl step s

/-- `π j` is the label arriving in position `j`, not the rank of label `j`. -/
def word (I : Instance) (π : Order I) : List (Label I) := List.ofFn (fun j => π j)

noncomputable def stateAfter (I : Instance) (π : Order I) (t : ℕ) : State :=
  runFrom [] (((word I π).take t).map I.size)

/-- Index in opening order, computed from the state just before arrival `j`. -/
noncomputable def destAt (I : Instance) (π : Order I) (j : Fin I.n) : ℕ :=
  let s := stateAfter I π j.val
  ((target s (I.size (π j))).map Fin.val).getD s.length

noncomputable def bins (I : Instance) (π : Order I) : ℕ :=
  (stateAfter I π I.n).length

end BFShared
