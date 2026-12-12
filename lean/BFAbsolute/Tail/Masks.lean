import BFAbsolute.Tail.Intervals

namespace BFAbsolute.Tail

/-- Five disjoint reserved stocks and a neutral class, matching columns 0–5. -/
inductive Role where
  | narrowMin | otherMin | broadMiddle | starter | mate | neutral
  deriving DecidableEq

def Medium (x : ℝ) : Prop := 1 / 4 < x ∧ x ≤ 1 / 2

def roleCap (m u x : ℝ) : Role → Prop
  | .narrowMin => Medium x ∧ x ≤ 1 - 2 * m
  | .otherMin => Medium x ∧ x ≤ 1 / 3
  | .broadMiddle => Medium x ∧ x ≤ m
  | .starter => 1 / 2 < x ∧ x ≤ u
  | .mate => Medium x ∧ x ≤ 1 - u
  | .neutral => True

def sizeFlags (m u x : ℝ) : CoreFlags :=
  ⟨Medium x ∧ x ≤ m, Medium x ∧ x ≤ 1 - 2 * m, Medium x ∧ x ≤ 1 / 3,
    1 / 2 < x ∧ x ≤ u, Medium x ∧ x ≤ 1 - u⟩

/-- The six conservative masks; giving an extra true flag at a tie is optional.
The high-volume marks do not create an additional score class. -/
def roleFlags (z : Regime) : Role → CoreFlags
  | .narrowMin => ⟨True, True, True, False, z = .r0 ∨ z = .r1 ∨ z = .r2 ∨ z = .r4⟩
  | .otherMin => ⟨True, z = .r4 ∨ z = .r7, True, False, z = .r0 ∨ z = .r1 ∨ z = .r4⟩
  | .broadMiddle => ⟨True, z = .r4 ∨ z = .r7, z = .r4 ∨ z = .r7, False, z = .r0 ∨ z = .r4⟩
  | .starter => ⟨False, False, False, True, False⟩
  | .mate => ⟨z ≠ .r0 ∧ z ≠ .r4, z = .r3 ∨ z = .r7, z = .r2 ∨ z = .r3 ∨ z = .r7, False, True⟩
  | .neutral => ⟨False, False, False, False, False⟩

/-- ABS-T-MASK: every assigned flag is a genuine size flag under its cell's
weak/strict cap relations. This lemma does not select or count the physical stocks. -/
theorem roleFlags_sound (m u x : ℝ) (z : Regime) (c : Role)
    (hz : z.valid m (1 - u)) (hc : roleCap m u x c) : (roleFlags z c).subflags (sizeFlags m u x) := by
  cases z <;> cases c <;> simp [Regime.valid, roleCap, Medium] at hz hc <;>
    simp [CoreFlags.subflags, roleFlags, sizeFlags, Medium, *] <;>
    (repeat' constructor) <;> linarith

theorem masked_waiting_le_actual {m u : ℝ} (x : ℕ → ℝ) (z : Regime) (c : ℕ → Role)
    (hz : z.valid m (1 - u)) (hc : ∀ i, roleCap m u (x i) (c i)) (n lo : ℕ) :
    earliestScore (waitingEligible (fun i => roleFlags z (c i))) n lo (n - lo) ≤
      earliestScore (waitingEligible (fun i => sizeFlags m u (x i))) n lo (n - lo) :=
  waiting_score_mono (fun i => roleFlags_sound m u (x i) z (c i) hz (hc i)) n lo

end BFAbsolute.Tail
