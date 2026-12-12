import BFAsymptotic.ThresholdPhysicalMask
import BFAsymptotic.PermutationPrefixBalance

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- Freezing additional indices inside a coarser history has no effect
on the finer fiber, apart from fixing the extra coordinates. -/
def nested_mask_equiv {n : ℕ} (T R : Finset (Fin n)) (ρ : Equiv.Perm (Fin n))
    (P : Fin n → Prop) (ref : FrozenOutside T ρ) (hR : R ⊆ T) :
    {π : FrozenOutside T ρ // markedBlockMask R P π.val = markedBlockMask R P ref.val} ≃
      FrozenOutside (freeBlockPositions R P ref.val) ref.val where
  toFun π := marked_block_fiber R P ref.val ⟨π.val.val,π.property⟩
  invFun π :=
    ⟨⟨π.val,fun i hi => (π.property i (fun h => hi (hR (Finset.mem_filter.mp h).1))).trans (ref.property i hi)⟩,
      ((marked_block_fiber R P ref.val).symm π).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem frozen_image_eq {n : ℕ} (T R : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)) (π : FrozenOutside T ρ) (hT : T ⊆ R) :
    R.map π.val.toEmbedding = R.map ρ.toEmbedding := by
  have he (j : Fin n) : j ∈ R ↔ ρ.symm (π.val j) ∈ R := by
    by_cases hj : j ∈ T
    · have hc (i : Fin T.card) : ρ.symm (π.val (T.equivFin.symm i).val) ∈ T := by
        rw [uniformOutside_witness T ρ π i,Equiv.symm_apply_apply]
        exact (T.equivFin.symm (frozen_order_fin T ρ π i)).property
      have hi := hc (T.equivFin ⟨j,hj⟩)
      rw [Equiv.symm_apply_apply] at hi
      exact ⟨fun _ => hT hi,fun _ => hT hj⟩
    · rw [π.property j hj,Equiv.symm_apply_apply]
  ext j
  simp only [Finset.mem_map_equiv]
  simpa only [Equiv.apply_symm_apply] using he (π.val.symm j)

/-- Mean of one coordinate of a uniform permutation, valid for any
real stock values. -/
theorem uniform_order_coordinate_mean {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    mean (fun π : Equiv.Perm (Fin n) => a (π i)) = mean a := by
  have h0 : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hh := perm_predictable_next (j := 0) h0 a (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul,permPrefix,Nat.not_lt_zero,if_false,Finset.sum_const_zero,sub_zero,
    Nat.cast_zero,CycleLaw.average_const] at hh
  have he := average_swap_positions (fun π => a (π ⟨0,h0⟩)) ⟨0,h0⟩ i
  simp only [Equiv.trans_apply,Equiv.swap_apply_left] at he
  have eqn := he.trans hh
  rw [uniform_average_mean] at eqn
  simpa only [mean,Fintype.card_fin] using eqn

/-- The fixed-history mean of the real band count. No IID hypothesis
on the remaining positions is used. -/
theorem frozen_band_mean {n : ℕ} (T R : Finset (Fin n)) (hR : R ⊆ T)
    (ρ : Equiv.Perm (Fin n)) (P : Fin n → Prop) :
    mean (fun π : FrozenOutside T ρ => ((R.filter (fun i => P (π.val i))).card:ℝ)) =
      (R.card:ℝ)*populationFraction (fun j : Fin T.card => P (ρ (T.equivFin.symm j).val)) := by
  let e := frozen_order_fin T ρ
  let a (j : Fin T.card) : ℝ := if P (ρ (T.equivFin.symm j).val) then 1 else 0
  have single (i : Fin n) (hi : i ∈ R) :
      mean (fun π : FrozenOutside T ρ => if P (π.val i) then (1:ℝ) else 0) = mean a := by
    let j := T.equivFin ⟨i,hR hi⟩
    have h (π : FrozenOutside T ρ) : π.val i = ρ (T.equivFin.symm (e π j)).val := by
      have H := uniformOutside_witness T ρ π j
      rwa [show T.equivFin.symm j = ⟨i,hR hi⟩ from T.equivFin.symm_apply_apply _] at H
    have H : (fun π : FrozenOutside T ρ => if P (π.val i) then (1:ℝ) else 0) = fun π => a (e π j) := by
      funext π
      simp only [h π,a]
    rw [H]
    exact (mean_comp e (fun π => a (π j))).trans (uniform_order_coordinate_mean a j)
  have hm : mean (fun π : FrozenOutside T ρ => ((R.filter (fun i => P (π.val i))).card:ℝ)) =
      ∑ i ∈ R, mean (fun π : FrozenOutside T ρ => if P (π.val i) then (1:ℝ) else 0) := by
    have H (π : FrozenOutside T ρ) : (((R.filter (fun i => P (π.val i))).card:ℕ):ℝ) = ∑ i ∈ R, if P (π.val i) then (1:ℝ) else 0 := by
      rw [Finset.sum_boole]
    simp only [H,mean,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
  have ha : mean a = populationFraction (fun j : Fin T.card => P (ρ (T.equivFin.symm j).val)) := by
    simp only [mean,populationFraction,a,Finset.sum_boole]
  rw [hm,Finset.sum_congr rfl single,Finset.sum_const,nsmul_eq_mul,ha]

end
end BFAsymptotic
