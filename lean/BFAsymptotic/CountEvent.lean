import BFAsymptotic.FiberFactorials
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Fin

namespace BFAsymptotic

private def wordComposition {A : Type*} {n : ℕ} (w : Fin n → A) : Sym A n :=
  ⟨(List.ofFn w : Multiset A), by simp⟩

private theorem ofFn_count_sum {A : Type*} [DecidableEq A] {n : ℕ} (w : Fin n → A) (a : A) :
    (List.ofFn w).count a = ∑ i, if w i = a then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    simp only [beq_iff_eq, add_comm]

private theorem composition_eq_iff_fibers {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (u v : Fin n → A) : wordComposition u = wordComposition v ↔
      ∀ a, Fintype.card {i // u i = a} = Fintype.card {i // v i = a} := by
  change (⟨(List.ofFn u : Multiset A), _⟩ : Sym A n) = ⟨(List.ofFn v : Multiset A), _⟩ ↔ _
  rw [Subtype.ext_iff, Multiset.ext]
  simp only [Multiset.coe_count, ofFn_count_sum, Finset.sum_boole, Nat.cast_id, Fintype.card_subtype]

/-- L4-M: the exact integer-mean type event has probability at least the
reciprocal stars-and-bars count under the normalized iid word law. -/
theorem integer_mean_type_mass_ge {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (s : Fin n → A) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) (hnorm : ∑ a, q a = 1)
    (hmeans : ∀ a, q a = (Fintype.card {i // s i = a} : ℝ) / (n : ℝ)) :
    1 / (((Fintype.card A + n - 1).choose n : ℕ) : ℝ) ≤ typeMass q s := by
  classical
  let p : (Fin n → A) → Sym A n := wordComposition
  let weight (z : Sym A n) : ℝ := ∑ w with p w = z, wordWeight q w
  have total : ∑ z, weight z = 1 := by
    unfold weight
    rw [Finset.sum_fiberwise Finset.univ p]
    unfold wordWeight
    rw [← Fintype.sum_pow q n, hnorm, one_pow]
  have local_bound (z : Sym A n) (_ : z ∈ (Finset.univ : Finset (Sym A n))) : weight z ≤ typeMass q s := by
    by_cases he : ∃ w, p w = z
    · obtain ⟨w, rfl⟩ := he
      have hid : weight (p w) = typeMass q w := by
        unfold weight typeMass
        apply Finset.sum_subtype
        intro v
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, p] using (composition_eq_iff_fibers v w)
      rw [hid]
      apply type_mass_integer_mean_is_mode
      simpa using hmeans
    · have hempty : (Finset.univ.filter (fun w => p w = z)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact he ⟨w, (Finset.mem_filter.mp hw).2⟩
      unfold weight
      rw [hempty, Finset.sum_empty]
      unfold typeMass
      exact Finset.sum_nonneg (fun w _ => Finset.prod_nonneg fun i _ => hq (w.val i))
  have hb := Finset.sum_le_sum local_bound
  rw [total, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Sym.card_sym_eq_choose] at hb
  have hc : 0 < (Fintype.card A + n - 1).choose n := by
    rw [← Sym.card_sym_eq_choose]
    exact Fintype.card_pos_iff.mpr ⟨p s⟩
  have hp : (0 : ℝ) < ((Fintype.card A + n - 1).choose n : ℝ) := by exact_mod_cast hc
  exact (div_le_iff₀ hp).2 (by simpa only [mul_comm (typeMass q s)] using hb)

/-- L4-M in the `s - 1` stars-and-bars notation of the main proof. -/
theorem mean_type_mass {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (hn : 0 < n) (s : Fin n → A) (q : A → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hnorm : ∑ a, q a = 1)
    (hmeans : ∀ a, q a * (n : ℝ) = (Fintype.card {i // s i = a} : ℝ)) :
    1 / (((n + Fintype.card A - 1).choose (Fintype.card A - 1) : ℕ) : ℝ) ≤ typeMass q s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨s ⟨0, hn⟩⟩
  have m := integer_mean_type_mass_ge s q hq hnorm (fun a => (eq_div_iff hn').mpr (hmeans a))
  rw [Nat.choose_symm_of_eq_add (a := Fintype.card A - 1) (b := n) (by omega)]
  simpa only [Nat.add_comm n (Fintype.card A)] using m

end BFAsymptotic
