import BFShared.Run
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-! The offline optimum depends on the fixed labelled input, not its arrival order. -/

namespace BFShared

noncomputable section

/-- Total volume of all labels, each counted once. -/
def volume (I : Instance) : ℝ := ∑ i : Label I, I.size i

/-- Load in row `j` of the total assignment `f`. Empty rows have load zero. -/
def rowLoad (I : Instance) {b : ℕ} (f : Label I → Fin b) (j : Fin b) : ℝ :=
  ∑ i with f i = j, I.size i

def Feasible (I : Instance) (b : ℕ) : Prop :=
  ∃ f : Label I → Fin b, ∀ j, rowLoad I f j ≤ 1

theorem feasible_singletons (I : Instance) : Feasible I I.n := by
  refine ⟨id, fun j => ?_⟩
  have h : (Finset.univ.filter fun i : Label I => i = j) = {j} := by
    ext i
    simp
  simpa [rowLoad, h] using I.size_le_one j

/-- The least feasible number of unit bins, with no privileged packing in `Instance`. -/
def opt (I : Instance) : ℕ := by
  classical
  exact Nat.find ⟨I.n, feasible_singletons I⟩

/-- SH-OPT: positive, feasible and minimal. -/
theorem opt_spec (I : Instance) :
    0 < opt I ∧ Feasible I (opt I) ∧ ∀ b, Feasible I b → opt I ≤ b := by
  classical
  have h : Feasible I (opt I) := Nat.find_spec ⟨I.n, feasible_singletons I⟩
  have hpos : 0 < opt I := by
    obtain ⟨f, _⟩ := h
    exact Nat.zero_lt_of_lt (f ⟨0, I.n_pos⟩).isLt
  exact ⟨hpos, h, fun _ hb => Nat.find_min' ⟨I.n, feasible_singletons I⟩ hb⟩

/-- Partition of the total volume by the fibers of any assignment. -/
theorem sum_rowLoad (I : Instance) {b : ℕ} (f : Label I → Fin b) :
    ∑ j, rowLoad I f j = volume I :=
  Finset.sum_fiberwise Finset.univ f I.size

theorem volume_le_of_feasible (I : Instance) {b : ℕ} (hb : Feasible I b) :
    volume I ≤ (b : ℝ) := by
  obtain ⟨f, hf⟩ := hb
  rw [← sum_rowLoad I f]
  calc
    ∑ j, rowLoad I f j ≤ ∑ _ : Fin b, (1 : ℝ) := Finset.sum_le_sum fun j _ => hf j
    _ = (b : ℝ) := by simp

/-- SH-VOL. -/
theorem volume_le_opt (I : Instance) : volume I ≤ (opt I : ℝ) :=
  volume_le_of_feasible I (opt_spec I).2.1

end

end BFShared
