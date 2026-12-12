import BFAbsolute.Rank78.Expectation
import BFAbsolute.Rank78.MeshLimit

namespace BFAbsolute.Rank78

open BFShared

noncomputable section

private theorem finiteMean_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    finiteMean (fun x => f x+g x) = finiteMean f + finiteMean g := by
  simp only [finiteMean, Finset.sum_add_distrib, add_div]

private theorem finiteMean_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    finiteMean (fun x => f x-g x) = finiteMean f - finiteMean g := by
  simp only [finiteMean, Finset.sum_sub_distrib, sub_div]

private theorem finiteMean_mul {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    finiteMean (fun x => c*f x) = c*finiteMean f := by
  simp only [finiteMean, ← Finset.mul_sum, mul_div_assoc]

private theorem finiteMean_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    finiteMean (fun _ : A => c) = c := by
  have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  simp [finiteMean, nsmul_eq_mul, h.ne', mul_comm]

/-- Auxiliary randomness can affect the candidate and all upper envelopes.
The left side still has precisely the original labeled permutation law.
The three component estimates are on the full clock space and may be
proved using three different comparison vectors. -/
theorem mean_Z_le_on_clock (I : Instance) {m : ℕ} (hm : 0 < m)
    (P H R : ClockSample I.n m → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ x, (¬∃ i j, i < j ∧ x.1 i = x.1 j) →
      (Z I (clockOrder x) : ℝ) ≤ 6 - 3 * D I + P x + H x - 3 * R x)
    (hbad : ∀ x, (∃ i j, i < j ∧ x.1 i = x.1 j) →
      (Z I (clockOrder x) : ℝ) ≤ 6 - 3 * D I + P x + H x - 3 * R x + C)
    {p h r : ℝ} (hp : finiteMean P ≤ p) (hh : finiteMean H ≤ h) (hr : r ≤ finiteMean R) :
    permMean I (fun π => (Z I π : ℝ)) ≤
      6 - 3 * D I + p + h - 3 * r + C * ((clockPairs I.n).card : ℝ) / (m : ℝ) := by
  letI : Nonempty (ClockSample I.n m) := ⟨(fun _ => ⟨0,hm⟩, Equiv.refl _)⟩
  have hmean := clock_mean_le_with_collision hm (fun x => (Z I (clockOrder x) : ℝ))
    (fun x => 6 - 3 * D I + P x + H x - 3 * R x) C hC hgood hbad
  rw [clockOrder_permMean I hm (fun π => (Z I π : ℝ))] at hmean
  simp only [finiteMean_sub, finiteMean_add, finiteMean_mul, finiteMean_const] at hmean
  linarith only [hmean, hp, hh, hr]

/-- Remove the collision charge for one fixed instance before taking the
supremum over inputs. No bound on the number of labels in terms of OPT. -/
theorem mean_Z_le_of_aligned_clocks (I : Instance) {G : ℕ} (hG : 0 < G) {B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q : ℕ, 0 < q → permMean I (fun π => (Z I π : ℝ)) ≤
      B + C * ((clockPairs I.n).card : ℝ) / (G*q : ℕ)) :
    permMean I (fun π => (Z I π : ℝ)) ≤ B :=
  le_of_mesh_errors hG (mul_nonneg hC (Nat.cast_nonneg _)) h

end

end BFAbsolute.Rank78
