import BFAbsolute.Prefix.Records
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Expect

namespace BFAbsolute.Prefix

open BFShared
open scoped BigOperators

/-- Identify the first `m` slots inside a word of length `n`. -/
def prefixSlots {m n : ℕ} (h : m ≤ n) : Fin m ≃ {j : Fin n // j.val < m} where
  toFun j := ⟨j.castLE h, j.isLt⟩
  invFun j := ⟨j.val.val, j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extend a permutation of the first `m` slots by fixing the others. -/
def extendPrefix {m n : ℕ} (h : m ≤ n) (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  ρ.extendDomain (prefixSlots h)

@[simp] theorem extendPrefix_apply {m n : ℕ} (h : m ≤ n) (ρ : Equiv.Perm (Fin m)) (j : Fin m) :
    extendPrefix h ρ (j.castLE h) = (ρ j).castLE h :=
  ρ.extendDomain_apply_image (prefixSlots h) j

private theorem rotate_word_record {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (w : Fin n → ℝ) (r : Fin m) :
    letI : NeZero m := ⟨hm.ne'⟩
    record (fun j => wordStep w ((r.val + j) % m)) (m - 1) =
      record (wordStep (fun j => w (extendPrefix hmn (Equiv.addLeft r) j))) (m - 1) := by
  letI : NeZero m := ⟨hm.ne'⟩
  apply record_congr
  intro j hj
  have hj' : j < m := by omega
  let k : Fin m := ⟨j, hj'⟩
  change wordStep w ((r.val + k.val) % m) =
    wordStep (fun j => w (extendPrefix hmn (Equiv.addLeft r) j)) (k.castLE hmn).val
  rw [wordStep_val, extendPrefix_apply]
  change wordStep w (r + k).val = w ((r + k).castLE hmn)
  exact wordStep_val w ((r + k).castLE hmn)

/-- Realization-level invariance of a finite sampling space under all slot permutations. -/
def PositionInvariant {Ω : Type*} {n : ℕ} (w : Ω → Fin n → ℝ) : Prop :=
  ∀ ρ : Equiv.Perm (Fin n), ∃ e : Equiv.Perm Ω, ∀ o j, w (e o) j = w o (ρ j)

private theorem mean_rotate_record {Ω : Type*} [Fintype Ω] {n m : ℕ}
    (w : Ω → Fin n → ℝ) (hw : PositionInvariant w) (hm : 0 < m) (hmn : m ≤ n) (r : Fin m) :
    (𝔼 o : Ω, record (fun j => wordStep (w o) ((r.val + j) % m)) (m - 1)) =
      𝔼 o : Ω, record (wordStep (w o)) (m - 1) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let ρ := extendPrefix hmn (Equiv.addLeft r)
  obtain ⟨e, he⟩ := hw ρ
  apply Fintype.expect_equiv e
  intro o
  rw [rotate_word_record hm hmn]
  have hword : (fun j => w o (ρ j)) = w (e o) := funext fun j => (he o j).symm
  rw [hword]

private theorem mean_record_of_invariant {Ω : Type*} [Fintype Ω] {n t : ℕ}
    (w : Ω → Fin n → ℝ) (hw : PositionInvariant w) (ht : t < n) :
    (𝔼 o : Ω, record (wordStep (w o)) t) =
      (𝔼 o : Ω, max (height (wordStep (w o)) (t + 1)) 0) / ((t : ℝ) + 1) := by
  let m := t + 1
  let inc := fun o : Ω => record (wordStep (w o)) t
  let pos := fun o : Ω => max (height (wordStep (w o)) m) 0
  have hf (o : Ω) : pos o = ∑ r ∈ Finset.range m, record (fun j => wordStep (w o) ((r + j) % m)) t := by
    simpa [m, pos] using (rotations_sum_records (wordStep (w o)) m (Nat.succ_pos t)).symm
  have hm : (𝔼 o : Ω, pos o) = (m : ℝ) * (𝔼 o : Ω, inc o) := by
    rw [Finset.expect_congr rfl (fun o _ => hf o), Finset.expect_sum_comm]
    have hsum : (∑ r ∈ Finset.range m,
        (𝔼 o : Ω, record (fun j => wordStep (w o) ((r + j) % m)) t)) = ∑ _r ∈ Finset.range m, (𝔼 o : Ω, inc o) := by
      apply Finset.sum_congr rfl
      intro r hr
      let q : Fin m := ⟨r, Finset.mem_range.mp hr⟩
      exact mean_rotate_record w hw (Nat.succ_pos t) (Nat.succ_le_of_lt ht) q
    rw [hsum]
    simp [nsmul_eq_mul]
  change (𝔼 o : Ω, inc o) = (𝔼 o : Ω, pos o) / ((t : ℝ) + 1)
  rw [eq_div_iff (by positivity : (t : ℝ) + 1 ≠ 0), mul_comm]
  simpa [m, Nat.cast_succ] using hm.symm

/-- First-moment Hunt–Dyson identity, expressed entirely on the original finite
word law. Neither labels nor sizes are assumed to be distinct on a realization. -/
theorem hunt_dyson_of_invariant {Ω : Type*} [Fintype Ω] {n : ℕ}
    (w : Ω → Fin n → ℝ) (hw : PositionInvariant w) :
    (𝔼 o : Ω, peak (wordStep (w o)) n) = ∑ t ∈ Finset.range n,
      (𝔼 o : Ω, max (height (wordStep (w o)) (t + 1)) 0) / ((t : ℝ) + 1) := by
  rw [Finset.expect_congr rfl (fun o _ => peak_eq_sum_records (wordStep (w o)) n), Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun t ht => mean_record_of_invariant w hw (Finset.mem_range.mp ht)

/-- Uniform independent draws are invariant under slot permutations. -/
theorem iid_position_invariant {A : Type*} (x : A → ℝ) (n : ℕ) :
    PositionInvariant (fun w : Fin n → A => fun j => x (w j)) := by
  intro ρ
  exact ⟨ρ.symm.arrowCongr (Equiv.refl A), fun _ _ => rfl⟩

/-- Precomposition permutes the arrival slots of a finite labelled array. -/
theorem fin_perm_position_invariant (n : ℕ) (x : Fin n → ℝ) :
    PositionInvariant (fun π : Equiv.Perm (Fin n) => fun j => x (π j)) := by
  intro ρ
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun π => ρ.trans π
      invFun := fun π => ρ.symm.trans π
      left_inv := fun π => Equiv.ext fun j => congrArg π (ρ.apply_symm_apply j)
      right_inv := fun π => Equiv.ext fun j => congrArg π (ρ.symm_apply_apply j) }
  exact ⟨e, fun _ _ => rfl⟩

/-- The labelled shuffle acts on positions by precomposition, never by merging equal sizes. -/
theorem perm_position_invariant (I : Instance) (x : Label I → ℝ) :
    PositionInvariant (fun π : Order I => fun j => x (π j)) := fin_perm_position_invariant I.n x

/-- ABS-HD, on the finite law of first-prefix sums of the labelled shuffle. -/
theorem hunt_dyson (I : Instance) (x : Label I → ℝ) :
    (𝔼 π : Order I, peak (wordStep (fun j => x (π j))) I.n) = ∑ t ∈ Finset.range I.n,
      (𝔼 π : Order I, max (height (wordStep (fun j => x (π j))) (t + 1)) 0) / ((t : ℝ) + 1) :=
  hunt_dyson_of_invariant _ (perm_position_invariant I x)

end BFAbsolute.Prefix
