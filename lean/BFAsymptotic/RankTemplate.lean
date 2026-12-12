import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic

namespace BFAsymptotic

private def groupHead (q i : ℕ) : ℕ := (i / q) * q

/-- U2-RANK: on a descending size list (extended to an antitone function),
rounding up to the group head preserves the original size lower bound. The
rounded tail after skipping `q - 1` labels can reuse earlier original slots.
The injection is on labels, so ties do not collapse demand or supply. -/
theorem rank_group_template (N q : ℕ) (hq : 0 < q) (x : ℕ → ℝ) (hx : Antitone x) :
    (∀ i : Fin N, x i ≤ x (groupHead q i)) ∧
    ∃ f : {i : Fin N // q - 1 ≤ i.val} ↪ Fin N,
      ∀ i, (f i).val = i.val.val - (q - 1) ∧
        x (groupHead q i.val) ≤ x (f i) := by
  have decomp (i : ℕ) : groupHead q i + i % q = i := by
    unfold groupHead
    simpa only [Nat.mul_comm (i / q) q, Nat.add_comm] using (Nat.mod_add_div i q)
  have bound (i : ℕ) : i - (q-1) ≤ groupHead q i := by
    have hmod := Nat.mod_lt i hq
    have hd := decomp i
    omega
  refine ⟨fun i => hx (by have hd := decomp i; omega), ?_⟩
  let f (i : {i : Fin N // q - 1 ≤ i.val}) : Fin N :=
    ⟨i.val.val - (q - 1), (Nat.sub_le ..).trans_lt i.val.isLt⟩
  refine ⟨⟨f, ?_⟩, fun i => ⟨rfl, hx (bound i.val)⟩⟩
  intro i j hij
  have hf := congrArg Fin.val hij
  change i.val.val - (q - 1) = j.val.val - (q - 1) at hf
  apply Subtype.ext
  apply Fin.ext
  have hi := i.property
  have hj := j.property
  omega

end BFAsymptotic
