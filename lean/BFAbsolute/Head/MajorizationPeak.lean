import BFAbsolute.Head.Majorization
import BFAbsolute.Head.MajorizationAssembly
import BFAbsolute.Head.PeakConvex

namespace BFAbsolute.Head

open scoped BigOperators

/-- Apply the three-entry hull comparison to the averaged, scalar-postprocessed
prefix peak of a single padded row. -/
theorem peakFunctional_le_threeEntryRow {n : ℕ} {φ : ℝ → ℝ}
    (hm : Monotone φ) (hc : ConvexOn ℝ Set.univ φ) {x : Fin n → ℝ} {ip ia ib : Fin n}
    (hpa : ip ≠ ia) (hpb : ip ≠ ib) (hab : ia ≠ ib) {p a b : ℝ}
    (htotal : (∑ i, x i) = p + a + b) (hlower : ∀ i, a ≤ x i)
    (hpos : (∑ i, max (x i) 0) ≤ p) :
    peakFunctional φ x ≤ peakFunctional φ (threeEntryRow ip ia ib p a b) :=
  peakFunctional_le_of_orbitHull hm hc
    (mem_orbitHull_threeEntryRow hpa hpb hab htotal hlower hpos)

/-- Whole-deck peak comparison from orbit hulls on every fiber of a row assignment. -/
theorem peakFunctional_le_of_row_fibers {n : ℕ} {ρ : Type*} [Finite ρ] (row : Fin n → ρ)
    {φ : ℝ → ℝ} (hm : Monotone φ) (hc : ConvexOn ℝ Set.univ φ) {x y : Fin n → ℝ}
    (h : ∀ r, (fun i : {j // row j = r} => x i.1) ∈ convexHull ℝ
      (Set.range fun σ : Equiv.Perm {j // row j = r} => (fun i => y i.1) ∘ σ)) :
    peakFunctional φ x ≤ peakFunctional φ y :=
  peakFunctional_le_of_orbitHull hm hc (mem_orbitHull_of_fibers row h)

end BFAbsolute.Head
