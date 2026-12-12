import BFAbsolute.Cert.TailIntervalMass

namespace BFAbsolute.Cert.TailIntervalMass

open BFAbsolute.Tail CellArithmetic

/-- A local numerator needs only one previous layer, never the full table. -/
def localQ (prev : Fin 72 → ℕ) (s : Fin 72) (a : Fin 6) : ℕ :=
  hitNumerator (table3.next s a).2 * prev (table3.next s a).1

/-- A certificate for a pair of adjacent layers at the two inclusive endpoints. -/
def EndpointStep (b : DeficitBand) (l r : Fin 1000) (prev next : Fin 72 → ℕ) : Prop :=
  ∀ s : Fin 72,
    dot b l (localQ prev s) ≤ 6 * roleDen149 l * next s ∧
    dot b r (localQ prev s) ≤ 6 * roleDen149 r * next s

instance (b : DeficitBand) (l r : Fin 1000) (prev next : Fin 72 → ℕ) :
    Decidable (EndpointStep b l r prev next) := by
  unfold EndpointStep
  infer_instance

/-- Composition uses already proven local propositions, not a repeated
execution of the certificate verifier. -/
theorem upperTable_of_steps {b : DeficitBand} {l r : Fin 1000} {H : ℕ → Fin 72 → ℕ}
    (haff : AffineBetween b l r) (hzero : ∀ s, scale ≤ H 0 s)
    (hstep : ∀ j : Fin 42, EndpointStep b l r (H j.val) (H (j.val+1))) :
    UpperTable table3 b l r scale 42 H := by
  refine ⟨haff, hzero, ?_⟩
  intro j hj s
  exact hstep ⟨j, hj⟩ s

end BFAbsolute.Cert.TailIntervalMass
