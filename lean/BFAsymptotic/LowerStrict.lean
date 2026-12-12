import BFAsymptotic.ReplicaCycleGain
import BFAsymptotic.ReplicaRateAssembly

namespace BFAsymptotic

/-- The frozen strict lower bound in the shared random-order model. -/
theorem lower_strict : (7 : ℝ) / 6 < BFShared.rhoInf := by
  obtain ⟨q, hq, hgap⟩ := Bellman.cycle_gain_strict
  exact lower_of_replica_cycle_excess
    ⟨q, hq, (by norm_num : (0 : ℝ) < 258979 / 100000000000).trans hgap⟩

end BFAsymptotic
