import BFAsymptotic.ThresholdPhysicalReplay

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section
namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

/-- The remaining-order fiber in the core clock and the remaining-order
fiber in the physical clock are the very same finite experiment. -/
def headEquiv (a : ℕ) (ref : CoreFiber I t ρ) :
    FrozenOutside (future I t ρ a) (coreOrder I t ρ ref) ≃ FrozenOutside (remainingSites I t ρ a) ref.val := by
  let e := coreOrder I t ρ
  let c := site I t ρ
  let E (π : FrozenOutside (future I t ρ a) (e ref)) := e.symm π.val
  have hE (π : FrozenOutside (future I t ρ a) (e ref)) (i : Label I) (hi : i ∉ remainingSites I t ρ a) :
      (E π).val i = ref.val i := by
    by_cases hc : i ∈ coreSites I t ρ
    · have hm : i ∈ Set.range c := by change i ∈ Set.range ((coreSites I t ρ).orderEmbOfFin rfl); simpa only [Finset.range_orderEmbOfFin] using hc
      obtain ⟨j,rfl⟩ := hm
      have hj : j ∉ future I t ρ a := fun H => hi (Finset.mem_map.mpr ⟨j,H,rfl⟩)
      have Eq := report I t ρ (E π) j
      change (E π).val (c j) = stock I t ρ (e (e.symm π.val) j) at Eq
      rw [Equiv.apply_symm_apply,π.property j hj] at Eq
      exact Eq.trans (report I t ρ ref j).symm
    · exact ((E π).property i hc).trans (ref.property i hc).symm
  let R (η : FrozenOutside (remainingSites I t ρ a) ref.val) : CoreFiber I t ρ :=
    ⟨η.val,fun i hi => (η.property i (fun h => hi ((remainingSites_mem I t ρ a i).mp h).1)).trans (ref.property i hi)⟩
  have hR (η : FrozenOutside (remainingSites I t ρ a) ref.val) (i : Fin (N I t ρ)) (hi : i ∉ future I t ρ a) :
      e (R η) i = e ref i := by
    have hf : c i ∉ remainingSites I t ρ a := by
      intro H
      obtain ⟨j,hj,he⟩ := Finset.mem_map.mp H
      exact hi ((c.injective he) ▸ hj)
    have h := η.property (c i) hf
    apply (stock I t ρ).injective
    exact (report I t ρ (R η) i).symm.trans (h.trans (report I t ρ ref i))
  exact ⟨fun π => ⟨(E π).val,hE π⟩,fun η => ⟨e (R η),hR η⟩,
    fun π => Subtype.ext (e.apply_symm_apply π.val),fun η => Subtype.ext (congrArg (fun p : CoreFiber I t ρ => p.val) (e.symm_apply_apply (R η)))⟩

theorem headEquiv_report (a : ℕ) (ref : CoreFiber I t ρ)
    (π : FrozenOutside (future I t ρ a) (coreOrder I t ρ ref)) :
    (headEquiv I t ρ a ref π).val = ((coreOrder I t ρ).symm π.val).val := rfl

/-- Tail CDF measured in the core permutation clock. -/
def residualCDFError (size : Fin (N I t ρ) → ℝ) (a : ℕ) (π : Equiv.Perm (Fin (N I t ρ))) : ℝ :=
  thresholdDeviation (· ≤ ·) size (future I t ρ a).card ((future I t ρ a).map π.toEmbedding)/(future I t ρ a).card

end CoreCalendar
end
end BFAsymptotic
