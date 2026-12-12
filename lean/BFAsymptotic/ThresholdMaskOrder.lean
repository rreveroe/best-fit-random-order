import BFAsymptotic.ThresholdBlockSuffixMean

namespace BFAsymptotic
open WarmSampling BFShared
open scoped Classical

noncomputable section

/-- The exact fiber obtained by freezing the labels outside prescribed
positions. It also fixes the unordered stock on those positions. -/
abbrev FrozenOutside {A : Type*} (T : Finset A) (ρ : Equiv.Perm A) :=
  {π : Equiv.Perm A // ∀ j ∉ T, π j = ρ j}

private theorem relative_maps_inside {A : Type*} (T : Finset A) (ρ : Equiv.Perm A) (π : FrozenOutside T ρ)
    (j : ↥T) : ρ.symm (π.val j.val) ∈ T := by
  by_contra h
  have he := π.property _ h
  rw [Equiv.apply_symm_apply] at he
  have he' : j.val = ρ.symm (π.val j.val) := π.val.injective he.symm
  exact h (he' ▸ j.property)

private def relativeOrder {A : Type*} [Fintype A] (T : Finset A) (ρ : Equiv.Perm A) (π : FrozenOutside T ρ) : Equiv.Perm (↥T) :=
  Equiv.ofBijective (fun j => ⟨ρ.symm (π.val j.val),relative_maps_inside T ρ π j⟩) (by
    apply Finite.injective_iff_bijective.mp
    intro j k he
    exact Subtype.ext (π.val.injective (ρ.symm.injective (congrArg Subtype.val he))))

/-- Every order of the remaining stock has exactly one lift after the
complementary label word is fixed. The equivalence does not include a
post-block target, witness bin or opening count. -/
def frozen_outside_equiv {A : Type*} [Fintype A] (T : Finset A) (ρ : Equiv.Perm A) : FrozenOutside T ρ ≃ Equiv.Perm (↥T) where
  toFun := relativeOrder T ρ
  invFun σ := ⟨(Equiv.Perm.ofSubtype σ).trans ρ,fun i hi => by
    simp only [Equiv.trans_apply,Equiv.Perm.ofSubtype_apply_of_not_mem _ hi]⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    by_cases hj : j ∈ T
    · have he := Equiv.Perm.ofSubtype_apply_coe (p := (· ∈ T)) (relativeOrder T ρ π) ⟨j,hj⟩
      change ρ ((Equiv.Perm.ofSubtype (relativeOrder T ρ π)) j) = π.val j
      rw [he]
      exact ρ.apply_symm_apply _
    · change ρ ((Equiv.Perm.ofSubtype _) j) = π.val j
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hj,π.property _ hj]
  right_inv σ := by
    apply Equiv.ext
    intro j
    apply Subtype.ext
    change ρ.symm (ρ ((Equiv.Perm.ofSubtype σ) j.val)) = (σ j).val
    rw [Equiv.symm_apply_apply,Equiv.Perm.ofSubtype_apply_coe]

/-- Reindex the free positions as a standard `Fin` clock. The original
label at free position i can be read by first applying this uniform
relative permutation and then the fixed reference enumeration. -/
def frozen_order_fin {A : Type*} [Fintype A] (T : Finset A) (ρ : Equiv.Perm A) : FrozenOutside T ρ ≃ Equiv.Perm (Fin T.card) :=
  (frozen_outside_equiv T ρ).trans (Equiv.permCongr T.equivFin)

theorem uniformOutside_witness {A : Type*} [Fintype A] (T : Finset A) (ρ : Equiv.Perm A)
    (π : FrozenOutside T ρ) (i : Fin T.card) :
    π.val (T.equivFin.symm i).val = ρ (T.equivFin.symm (frozen_order_fin T ρ π i)).val := by
  simp only [frozen_order_fin,Equiv.trans_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact (ρ.apply_symm_apply _).symm

/-- One finer-mask estimate implies the corresponding coarse-history
estimate after weighting by the true mask frequencies. -/
theorem finer_fiber_mean_le {Ω H M : Type*} [Fintype Ω] [Fintype M] [DecidableEq H] [DecidableEq M]
    (past : Ω → H) (mask : Ω → M) (f : Ω → ℝ) (h : H) (b : ℝ)
    (hne : Nonempty {ω // past ω = h})
    (hf : ∀ j, Nonempty {ω : {x // past x = h} // mask ω.val = j} →
      mean (fun ω : {ω : {x // past x = h} // mask ω.val = j} => f ω.val.val) ≤ b) :
    fiberMean past f h ≤ b := by
  letI : Nonempty {ω // past ω = h} := hne
  exact mean_le_of_fiber_mean_le (fun (ω : {x // past x = h}) => mask ω.val) (fun ω => f ω.val) b hf

/-- The mask can keep arbitrary deterministic block positions and omit
only labels satisfying a head-fixed size test. All other coordinates
are exposed, and no block outcome is exposed. -/
def markedBlockMask {A : Type*} [Fintype A] (positions : Finset A) (mark : A → Prop) (π : Equiv.Perm A) : A → Option A :=
  fun i => if i ∈ positions ∧ mark (π i) then none else some (π i)

def freeBlockPositions {A : Type*} [Fintype A] (positions : Finset A) (mark : A → Prop) (π : Equiv.Perm A) : Finset A :=
  positions.filter (fun i => mark (π i))

/-- Actual fiber of the marked-label experiment, including ties in
sizes, is exactly the fixed-complement permutation space. -/
def marked_block_fiber {A : Type*} [Fintype A] (positions : Finset A) (mark : A → Prop) (ρ : Equiv.Perm A) :
    {π : Equiv.Perm A // markedBlockMask positions mark π = markedBlockMask positions mark ρ} ≃
      FrozenOutside (freeBlockPositions positions mark ρ) ρ where
  toFun π := ⟨π.val,fun j hj => by
    have he := congrFun π.property j
    have hρ : ¬ (j ∈ positions ∧ mark (ρ j)) := fun h => hj (Finset.mem_filter.mpr h)
    by_cases hπ : j ∈ positions ∧ mark (π.val j)
    · simp only [markedBlockMask,if_pos hπ,if_neg hρ,reduceCtorEq] at he
    · simpa only [markedBlockMask,if_neg hπ,if_neg hρ,Option.some.injEq] using he⟩
  invFun π := ⟨π.val,funext (fun j => by
    by_cases hj : j ∈ freeBlockPositions positions mark ρ
    · obtain ⟨hP,hR⟩ := Finset.mem_filter.mp hj
      have hrem := relative_maps_inside _ ρ π (⟨j,hj⟩ : ↥(freeBlockPositions positions mark ρ))
      have hmark := (Finset.mem_filter.mp hrem).2
      rw [ρ.apply_symm_apply] at hmark
      have hl : j ∈ positions ∧ mark (π.val j) := ⟨hP,hmark⟩
      have hr : j ∈ positions ∧ mark (ρ j) := ⟨hP,hR⟩
      simp only [markedBlockMask,if_pos hl,if_pos hr]
    · have he := π.property j hj
      simp only [markedBlockMask,he])⟩
  left_inv _ := rfl
  right_inv _ := rfl

end
end BFAsymptotic
