import BFAsymptotic.CutoffSettlementBridge
import BFAsymptotic.CutoffLaw
import BFAsymptotic.NodeLowVerified

namespace BFAsymptotic.Bellman
open TierKey CycleLaw LiveLayerBox

def replicaToNode : ReplicaType → NodeLetter 256
  | .inl (i,false) => .inl (if i.val = 0 then 1 else 0)
  | .inl (i,true) => .inl (if i.val = 0 then 2 else 3)
  | .inr (j,b) => .inr (b,j)

def nodeToReplica : NodeLetter 256 → ReplicaType
  | .inl j => .inl (![⟨1,false⟩,⟨0,false⟩,⟨0,true⟩,⟨1,true⟩] j)
  | .inr (b,j) => .inr (j,b)

def referenceAlphabet : ReplicaType ≃ NodeLetter 256 where
  toFun := replicaToNode
  invFun := nodeToReplica
  left_inv := by intro a; cases a with
    | inl i => revert i; decide +kernel
    | inr w => rcases w with ⟨j,b⟩; rfl
  right_inv := by intro a; cases a with
    | inl i => revert i; decide +kernel
    | inr w => rcases w with ⟨b,j⟩; rfl

private theorem same_letter (a : ReplicaType) : letterOfNode (referenceAlphabet a) = replicaLetter a := by
  cases a with
  | inl w => rcases w with ⟨i,b⟩; cases b <;> rfl
  | inr w =>
    rcases w with ⟨i,b⟩
    have h : embedTier i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    cases b
    · change LayerLetter.small (.outer (embedTier i)) = .small (.outer i)
      rw [h]
    · change LayerLetter.large (embedTier i) = .large i
      rw [h]

private theorem same_mass (a : ReplicaType) : (nodeMass 256 (referenceAlphabet a) : ℝ) = replicaLetterLaw.weight a := by
  cases a with
  | inl w =>
    have h : ∀ a : Fin 2 × Bool, nodeMass 256 (replicaToNode (.inl a)) = (batchWeight (.inl a) : ℚ)/5888 := by decide +kernel
    change (nodeMass 256 (replicaToNode (.inl w)) : ℝ) = _
    rw [h]
    simp [replicaLetterLaw,replicaProb]
  | inr w =>
    rcases w with ⟨i,b⟩
    cases b <;> norm_num [referenceAlphabet,replicaToNode,nodeMass,color,outer,colorMass,colorWeight,replicaLetterLaw,replicaProb,batchWeight]

/-- The node index 256 uses the actual product letter law, with precisely
one factor per physical arrival, identified by an explicit alphabet bijection. -/
theorem reference_node_average (n limit : ℕ) (settle : EnvelopeStock → ℚ) (c : ℚ) :
    (nodeAverage n limit 256 replicaScale settle c : ℝ) = (replicaLetterLaw.iid n).average
      (fun w => (cutoffScore limit replicaScale settle c (List.ofFn (replicaLetter ∘ w)) : ℝ)) := by
  classical
  let E : (Fin n → ReplicaType) ≃ (Fin n → NodeLetter 256) := Equiv.piCongrRight (fun _ => referenceAlphabet)
  unfold nodeAverage average
  rw [← E.sum_comp (fun w => (∏ i, nodeMass 256 (w i))*cutoffScore limit replicaScale settle c (List.ofFn (letterOfNode ∘ w))),tsum_fintype]
  push_cast
  apply Finset.sum_congr rfl
  intro w _
  have h : letterOfNode ∘ E w = replicaLetter ∘ w := funext (fun i => same_letter (w i))
  simp only [h, iid_weight_prod]
  congr 1
  exact Finset.prod_congr rfl (fun i _ => same_mass (w i))

/-- A positive node value at 256 tiers transfers in the required direction
to the complete reference cycle, separately from any interpolation. -/
theorem reference_node_le_cycle :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (nodeAverage 22 3 256 replicaScale (fastSettlement Archive.lowLookup) rate : ℝ) ≤
        q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) := by
  obtain ⟨q,hq,hn⟩ := replica_censored_lower
  refine ⟨q,hq,?_⟩
  rw [reference_node_average]
  refine ((replicaLetterLaw.iid 22).average_le ?_ Summable.of_finite Summable.of_finite).trans hn
  exact rational_cutoff_le_signed Archive.validated (fastSettlement Archive.lowLookup)
    (fast_settlement_le_L Archive.lowLookup Archive.low_dictionary_valid) 21

end BFAsymptotic.Bellman
