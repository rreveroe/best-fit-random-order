import BFAsymptotic.ReplicaNodeAssembly

namespace BFAsymptotic.Bellman
open TierKey CycleLaw

/-- The rational interpolation abscissae do not merge different archive
rows, even independently of the finite length restriction. -/
theorem archived_abscissa_injective : Function.Injective ArchivedArithmetic.node := by
  intro i j hij
  unfold ArchivedArithmetic.node at hij
  have he := eq_of_one_div_eq_one_div hij
  have hn : i+1 = j+1 := by exact_mod_cast he
  omega

/-- The interpolation consumes exactly the archive indices of `Fin 22`,
with no duplicate abscissa and no extrapolation row included in the sum. -/
theorem archived_abscissae_exact :
    let xs := (List.range 22).map ArchivedArithmetic.node
    xs.Nodup ∧ xs.length = 22 ∧
      ∀ x : ℚ, x ∈ xs ↔ ∃ i : Fin 22, ArchivedArithmetic.node i.val = x := by
  dsimp only
  refine ⟨List.nodup_range.map archived_abscissa_injective,by simp,?_⟩
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,List.mem_range.mp hi⟩,rfl⟩
  · rintro ⟨i,hi⟩
    exact ⟨i.val,List.mem_range.mpr i.isLt,hi⟩

/-- All and only the certified archive indices are substituted at the
signed interpolation nodes. -/
theorem cutoff_gap_of_node_vector (h : ∀ i : Fin 22, ArchivedNodeProof i.val) :
    (258979/100000000000 : ℚ) <
      nodeAverage 22 3 256 replicaScale (fastSettlement Archive.lowLookup) rate :=
  cutoff_gap_of_certified_nodes (fun i hi => h ⟨i,hi⟩)

/-- Each entry has the same statement `ArchivedNodeProof`, hence the
same settlement, stopping rule and signed combination. -/
theorem cycle_gap_of_node_vector (h : ∀ i : Fin 22, ArchivedNodeProof i.val) :
    ∃ q : CycleLaw ReplicaReturn, (∀ u, q.weight u = prefixWeight replicaLetterLaw u.val) ∧
      (258979/100000000000 : ℝ) < q.average (fun u => returnGain u-(49/138 : ℝ)*returnTime u) :=
  cycle_gap_of_cutoff_gap (cutoff_gap_of_node_vector h)

end BFAsymptotic.Bellman
