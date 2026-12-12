import BFAsymptotic.EnvelopeRefinement

namespace BFAsymptotic
open BFShared LiveLayerBox

/-- Map L1's type enumeration to the six-letter envelope's physical
four inner offsets and two outer families. -/
def replicaLetter : ReplicaType → LayerLetter
  | .inl (t,false) => .small (.inner (if t.val = 0 then 1 else 0))
  | .inl (t,true) => .small (.inner (if t.val = 0 then 2 else 3))
  | .inr (i,false) => .small (.outer i)
  | .inr (i,true) => .large i

theorem replica_letter_size (a : ReplicaType) : itemSize replicaScale (replicaLetter a) = sizeOfType a := by
  cases a with
  | inr b => rcases b with ⟨i,bl⟩; cases bl <;> rfl
  | inl b =>
    rcases b with ⟨t,bl⟩
    have ht : t.val = 0 ∨ t.val = 1 := by have hh := t.isLt; omega
    rcases ht with ht | ht
    · have he : t = (0 : Fin 2) := Fin.ext ht
      subst t
      cases bl <;> simp [itemSize,cap,replicaScale,replicaLetter,sizeOfType,numeratorOfType,
        LayerScale.size,LayerScale.smallOffset,innerOffset]
      ring
    · have he : t = (1 : Fin 2) := Fin.ext ht
      subst t
      cases bl <;> simp [itemSize,cap,replicaScale,replicaLetter,sizeOfType,numeratorOfType,
        LayerScale.size,LayerScale.smallOffset,innerOffset] <;> ring

theorem replica_min_item (a : ReplicaType) : minItem replicaScale ≤ sizeOfType a := by
  rw [← replica_letter_size]; exact min_le_item replicaScale _

theorem replica_min_attained : ∃ a : ReplicaType, sizeOfType a = minItem replicaScale := by
  refine ⟨.inl (1, false), ?_⟩
  simp [sizeOfType,numeratorOfType,minItem,cap,replicaScale,LayerScale.minSize]
  ring

/-- The prior coarse guarantee is applied to the actual fixed L1 witness.
Every further valid item is interpreted by shared `step`; active and
unfiltered opening counts agree. -/
theorem replica_reachable_coarse_step (w : List ReplicaType) (a : ReplicaType) :
    let s := runFrom [] (w.map sizeOfType)
    let t := step s (sizeOfType a)
    ∃ xs ys : List LiveLayerBox,
      activeLoads (minItem replicaScale) s = xs.map (load replicaScale) ∧
      activeLoads (minItem replicaScale) t = ys.map (load replicaScale) ∧
      CoarseStep (letterClass (replicaLetter a)) (xs.map atomClass) (ys.map atomClass) (t.length-s.length) := by
  have h := reachable_coarse_step replicaScale (w.map replicaLetter) (replicaLetter a)
  have he : itemSize replicaScale ∘ replicaLetter = sizeOfType := funext replica_letter_size
  simpa only [List.map_map, he, replica_letter_size] using h

end BFAsymptotic
