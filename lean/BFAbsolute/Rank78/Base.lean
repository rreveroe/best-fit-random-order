import BFAbsolute.Cut.Receipts

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

/-- Markable items lie in the quarter-to-half interval, open on the left. -/
def IsMarked (x : ℝ) : Prop := 1 / 4 < x ∧ x ≤ 1 / 2

def MarkedSet (I : Instance) (S : Finset (Label I)) : Prop :=
  ∀ a ∈ S, IsMarked (I.size a)

abbrev units (I : Instance) (a : Label I) : ℕ := priceUnits (1 / 4) (I.size a)

/-- A mark changes only the proof's available price, not BF or its clock. -/
def netUnits (I : Instance) (S : Finset (Label I)) (a : Label I) : ℕ :=
  if a ∈ S then 0 else units I a

def D (I : Instance) : ℕ := 3 * opt I - ∑ a : Label I, units I a

/-- This integer is signed; using truncated natural subtraction would lose
all savings. -/
def Z (I : Instance) (π : Order I) : ℤ := 6 * (bins I π : ℤ) - 9 * (opt I : ℤ)

/-- Six-box units on the same original clock. The prefix includes all
positions strictly below the number `t` of processed arrivals. -/
def prefixScore (I : Instance) (π : Order I) (t : ℕ) : ℝ :=
  ∑ j ∈ positions I t, (8 * I.size (π j) - 3 * (units I (π j) : ℝ))

def X (I : Instance) (π : Order I) (t : ℕ) : ℝ := prefixScore I π t - 3 * D I

def arrivals (I : Instance) (π : Order I) (S : Finset (Label I)) (t : ℕ) : Finset (Fin I.n) :=
  (positions I t).filter fun j => π j ∈ S

@[simp] theorem mem_arrivals {I : Instance} {π : Order I} {S : Finset (Label I)}
    {t : ℕ} {j : Fin I.n} : j ∈ arrivals I π S t ↔ j.val < t ∧ π j ∈ S := by
  simp [arrivals]

theorem arrivals_subset {I : Instance} (π : Order I) {S N : Finset (Label I)} (h : S ⊆ N) (t : ℕ) :
    arrivals I π S t ⊆ arrivals I π N t := by
  intro j hj
  exact mem_arrivals.mpr ⟨(mem_arrivals.mp hj).1, h (mem_arrivals.mp hj).2⟩

theorem units_marked {I : Instance} {a : Label I} (h : IsMarked (I.size a)) : units I a = 1 := by
  change priceUnits (1 / 4) (I.size a) = 1
  unfold priceUnits
  rw [if_neg (not_le_of_gt h.1), if_pos h.2]

theorem sum_units_le (I : Instance) : (∑ a : Label I, units I a) ≤ 3 * opt I := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  rw [← Finset.sum_fiberwise Finset.univ f (units I)]
  calc
    _ ≤ ∑ _ : Fin (opt I), (3 : ℕ) :=
      Finset.sum_le_sum fun j _ => row_units_le_three _ I.size _ le_rfl (fun a _ => I.size_pos a) (hf j)
    _ = 3 * opt I := by simp [Nat.mul_comm]

theorem sum_units_add_D (I : Instance) : (∑ a : Label I, units I a) + D I = 3 * opt I :=
  Nat.add_sub_of_le (sum_units_le I)

/-- Profit and prepaid window counts live on a single lattice of spacing 3. -/
theorem strict_gate_round (I : Instance) (π : Order I) (s : ℕ)
    (h : (Z I π : ℝ) + 3 * s < 9 - 3 * D I) :
    (Z I π : ℝ) + 3 * s ≤ 6 - 3 * D I := by
  have h' : Z I π + 3 * (s : ℤ) < 9 - 3 * (D I : ℤ) := by exact_mod_cast h
  have h'' : Z I π + 3 * (s : ℤ) ≤ 6 - 3 * (D I : ℤ) := by
    unfold Z at *
    omega
  exact_mod_cast h''

private def UnpaidCutEvent (I : Instance) (π : Order I) (S : Finset (Label I)) (t : ℕ) : Prop :=
  ∃ j : Fin I.n, j.val + 1 = t ∧ netUnits I S (π j) = 0 ∧ preLoad I π j ≤ 1 / 2

def cutTime (I : Instance) (π : Order I) (S : Finset (Label I)) : ℕ := by
  classical
  exact Nat.findGreatest (UnpaidCutEvent I π S) I.n

theorem cutTime_le (I : Instance) (π : Order I) (S : Finset (Label I)) : cutTime I π S ≤ I.n := by
  classical
  unfold cutTime
  exact Nat.findGreatest_le _

theorem cutTime_witness (I : Instance) (π : Order I) (S : Finset (Label I))
    (ht : cutTime I π S ≠ 0) :
    ∃ j : Fin I.n, j.val + 1 = cutTime I π S ∧ netUnits I S (π j) = 0 ∧ preLoad I π j ≤ 1 / 2 := by
  classical
  exact Nat.findGreatest_of_ne_zero (P := UnpaidCutEvent I π S) rfl ht

theorem after_cut_paid_or_high (I : Instance) (π : Order I) (S : Finset (Label I)) (j : Fin I.n)
    (hj : cutTime I π S ≤ j.val) (hu : netUnits I S (π j) = 0) : 1 / 2 < preLoad I π j := by
  classical
  apply lt_of_not_ge
  intro h
  have hgt : cutTime I π S < j.val + 1 := by omega
  apply Nat.findGreatest_is_greatest (P := UnpaidCutEvent I π S) hgt j.isLt
  exact ⟨j, rfl, hu, h⟩

theorem ordinary_or_marked_of_zero {I : Instance} {S : Finset (Label I)} {a : Label I}
    (h : netUnits I S a = 0) : I.size a ≤ 1 / 4 ∨ a ∈ S := by
  by_cases hm : a ∈ S
  · exact Or.inr hm
  · left
    by_contra! hlarge
    rw [netUnits, if_neg hm] at h
    change priceUnits (1 / 4) (I.size a) = 0 at h
    unfold priceUnits at h
    rw [if_neg (not_le_of_gt hlarge)] at h
    split at h <;> omega

end

end BFAbsolute.Rank78
