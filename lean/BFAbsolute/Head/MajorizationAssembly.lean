import Mathlib.Analysis.Convex.Combination
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Real.Basic

namespace BFAbsolute.Head

/-- Assemble rowwise orbit hulls over finitely many rows. The assembled hull
uses only permutations that act independently within the rows. The equivalence
`e` allows any numbering of the disjoint union of the rows. -/
theorem mem_rowwiseOrbitHull_of_rows {ρ γ : Type*} {β : ρ → Type*} [Finite ρ]
    (e : γ ≃ Σ r, β r) (x y : (r : ρ) → β r → ℝ)
    (h : ∀ r, x r ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (β r) => y r ∘ σ)) :
    (fun j : γ => x (e j).1 (e j).2) ∈ convexHull ℝ (Set.range fun
      σ : (r : ρ) → Equiv.Perm (β r) => fun j : γ => y (e j).1 (σ (e j).1 (e j).2)) := by
  let S : (r : ρ) → Set (β r → ℝ) := fun r => Set.range fun σ : Equiv.Perm (β r) => y r ∘ σ
  let flatten : ((r : ρ) → β r → ℝ) →ₗ[ℝ] (γ → ℝ) :=
    { toFun := fun z j => z (e j).1 (e j).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hx : x ∈ convexHull ℝ (Set.univ.pi S) := mem_convexHull_pi fun r _ => h r
  have hflat : flatten x ∈ convexHull ℝ (flatten '' Set.univ.pi S) := by
    rw [← flatten.image_convexHull]
    exact ⟨x, hx, rfl⟩
  refine convexHull_mono ?_ hflat
  rintro _ ⟨z, hz, rfl⟩
  have hz' (r : ρ) : ∃ σ : Equiv.Perm (β r), y r ∘ σ = z r := hz r (Set.mem_univ r)
  choose σ hσ using hz'
  exact ⟨σ, funext fun j => congrFun (hσ (e j).1) (e j).2⟩

/-- Assembled membership in the full permutation orbit hull. The witnesses in
`mem_rowwiseOrbitHull_of_rows` extend by conjugating the disjoint-union
permutation through the label equivalence. -/
theorem mem_orbitHull_of_rows_equiv {ρ γ : Type*} {β : ρ → Type*} [Finite ρ]
    (e : γ ≃ Σ r, β r) (x y : (r : ρ) → β r → ℝ)
    (h : ∀ r, x r ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (β r) => y r ∘ σ)) :
    (fun j : γ => x (e j).1 (e j).2) ∈ convexHull ℝ (Set.range fun τ : Equiv.Perm γ =>
      (fun j : γ => y (e j).1 (e j).2) ∘ τ) := by
  refine convexHull_mono ?_ (mem_rowwiseOrbitHull_of_rows e x y h)
  rintro _ ⟨σ, rfl⟩
  refine ⟨(e.trans (Equiv.Perm.sigmaCongrRight σ)).trans e.symm, ?_⟩
  funext j
  let eval (s : Σ r, β r) := y s.1 s.2
  change eval (e (e.symm ((Equiv.Perm.sigmaCongrRight σ) (e j)))) =
    eval ((Equiv.Perm.sigmaCongrRight σ) (e j))
  rw [e.apply_symm_apply]

/-- Form of disjoint-row assembly for a given row assignment: the components
are the actual fibers, so the input and comparison vectors keep their labels. -/
theorem mem_orbitHull_of_fibers {ρ γ : Type*} [Finite ρ] (row : γ → ρ) {x y : γ → ℝ}
    (h : ∀ r, (fun i : {j // row j = r} => x i.1) ∈ convexHull ℝ
      (Set.range fun σ : Equiv.Perm {j // row j = r} => (fun i => y i.1) ∘ σ)) :
    x ∈ convexHull ℝ (Set.range fun τ : Equiv.Perm γ => y ∘ τ) := by
  exact mem_orbitHull_of_rows_equiv (Equiv.sigmaFiberEquiv row).symm
    (fun _ i => x i.1) (fun _ i => y i.1) h

end BFAbsolute.Head
