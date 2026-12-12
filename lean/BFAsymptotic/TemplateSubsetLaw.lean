import BFAsymptotic.TemplateProbability

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

abbrev FixedSizeSubsets (J : Instance) (h : ℕ) := {W : Finset (Label J) // W.card = h}

def permutedLabels (J : Instance) (R : Finset (Label J)) (π : Order J) : FixedSizeSubsets J R.card :=
  ⟨R.map π.toEmbedding,Finset.card_map _⟩

private theorem perm_maps_finite {A : Type*} [Fintype A] (S T : Finset A) (h : S.card = T.card) :
    ∃ e : Equiv.Perm A, S.map e.toEmbedding = T := by
  let d : ↥S ≃ ↥T := S.equivFin.trans (T.equivFinOfCardEq h.symm).symm
  let e := d.extendSubtype
  refine ⟨e,?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    change e a ∈ T
    rw [d.extendSubtype_apply_of_mem _ ha]
    exact (d ⟨a,ha⟩).property
  · intro hi
    obtain ⟨⟨a,ha⟩,he⟩ := d.surjective ⟨i,hi⟩
    exact Finset.mem_map.mpr ⟨a,ha,(d.extendSubtype_apply_of_mem _ ha).trans (congrArg Subtype.val he)⟩

/-- A deterministic position block of any shape induces the uniform
law on its cardinality of labels. Each fiber has the same size, by a
bijection relabeling the image set. -/
theorem uniform_fixed_positions (J : Instance) (R : Finset (Label J)) (F : FixedSizeSubsets J R.card → ℝ) :
    permMean J (fun π => F (permutedLabels J R π)) = mean F := by
  let p := permutedLabels J R
  let r := p (Equiv.refl _)
  let c := Fintype.card {π // p π = r}
  have hc : 0 < c := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,rfl⟩⟩
  have h (w : FixedSizeSubsets J R.card) : Fintype.card {π // p π = w} = c := by
    obtain ⟨e,he⟩ := perm_maps_finite w.val r.val (w.property.trans r.property.symm)
    have hforward {π : Order J} (h : p π = w) : p (π.trans e) = r := by
      apply Subtype.ext
      change R.map (π.trans e).toEmbedding = r.val
      rw [show (π.trans e).toEmbedding = π.toEmbedding.trans e.toEmbedding from rfl,← Finset.map_map]
      exact (congrArg (Finset.map e.toEmbedding) (congrArg Subtype.val h)).trans he
    have hback {π : Order J} (h : p π = r) : p (π.trans e.symm) = w := by
      apply Subtype.ext
      change R.map (π.trans e.symm).toEmbedding = w.val
      rw [show (π.trans e.symm).toEmbedding = π.toEmbedding.trans e.symm.toEmbedding from rfl,← Finset.map_map,
        show R.map π.toEmbedding = r.val from congrArg Subtype.val h,← he,Finset.map_map]
      have hid : e.toEmbedding.trans e.symm.toEmbedding = Function.Embedding.refl _ := by
        apply Function.Embedding.ext
        intro x
        exact e.symm_apply_apply x
      rw [hid,Finset.map_refl]
    exact Fintype.card_congr {
      toFun := fun π => ⟨π.val.trans e,hforward π.property⟩
      invFun := fun π => ⟨π.val.trans e.symm,hback π.property⟩
      left_inv := fun π => Subtype.ext (Equiv.ext (fun i => e.symm_apply_apply (π.val i)))
      right_inv := fun π => Subtype.ext (Equiv.ext (fun i => e.apply_symm_apply (π.val i))) }
  exact uniform_mean_of_constant_fibers p c hc h F

end
end BFAsymptotic
