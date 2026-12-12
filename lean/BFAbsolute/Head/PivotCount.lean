import BFAbsolute.Head.Pivot
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

namespace BFAbsolute.Head.Pivot

open scoped BigOperators

/-- An assignment maps slots to drop labels; this is the slot of label `v`. -/
def virtualSlot {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin n)) : Fin n := σ.symm v

/-- Put the virtual label into slot `i` by swapping it with that slot's label. -/
def swapVirtual {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Equiv.Perm (Fin n) := (Equiv.swap i (virtualSlot v σ)).trans σ

@[simp] theorem virtualSlot_swapVirtual {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    virtualSlot v (swapVirtual v σ i) = i := by
  change (swapVirtual v σ i).symm v = i
  symm
  rw [(swapVirtual v σ i).eq_symm_apply]
  simp [swapVirtual, virtualSlot]

/-- The image assignment and the old virtual slot recover the source assignment. -/
@[simp] theorem swapVirtual_undo {n : ℕ} (v : Fin n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    swapVirtual v (swapVirtual v σ i) (virtualSlot v σ) = σ := by
  apply Equiv.ext
  intro j
  change σ (Equiv.swap i (virtualSlot v σ)
    (Equiv.swap (virtualSlot v σ) (virtualSlot v (swapVirtual v σ i)) j)) = σ j
  rw [virtualSlot_swapVirtual, Equiv.swap_comm (virtualSlot v σ) i, Equiv.swap_apply_self]

open Classical in
/-- Good assignments, each read from just after its own virtual label. -/
noncomputable def goodAssignments {n : ℕ} [NeZero n] (gain weight : Fin n → ℝ) (v : Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ => CutGood gain (weight ∘ σ) (virtualSlot v σ) (weight v)

@[simp] theorem mem_goodAssignments {n : ℕ} [NeZero n] (gain weight : Fin n → ℝ)
    (v : Fin n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ goodAssignments gain weight v ↔ CutGood gain (weight ∘ σ) (virtualSlot v σ) (weight v) := by
  classical
  simp [goodAssignments]

/-- Every assignment sends out at least two good swaps. Each good assignment
receives at most `n`, since its preimage is determined by the old virtual slot. -/
theorem goodAssignments_card_bound {n : ℕ} [NeZero n] (gain weight : Fin n → ℝ) (v : Fin n)
    (hn : 2 ≤ n) (hd : 0 ≤ weight v) (hg : ∀ j, 0 ≤ gain j)
    (hb : ∀ j, weight j ≤ weight v) (hD : weight v ≤ cycleDecline gain weight) :
    2 * Fintype.card (Equiv.Perm (Fin n)) ≤ n * (goodAssignments gain weight v).card := by
  classical
  let S (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun i => swapVirtual v σ i ∈ goodAssignments gain weight v
  let E := Finset.univ.sigma S
  have hS (σ : Equiv.Perm (Fin n)) : 2 ≤ (S σ).card := by
    have hv : (weight ∘ σ) (virtualSlot v σ) = weight v := by simp [virtualSlot]
    have hcycle : cycleDecline gain (weight ∘ σ) = cycleDecline gain weight := by
      unfold cycleDecline
      simp only [Function.comp_apply, Equiv.sum_comp σ weight]
    obtain ⟨i, j, hij, hi, hj⟩ := two_good_swap_positions hn hd hg hv
      (fun j => hb (σ j)) (hcycle.symm ▸ hD)
    have hmem (k : Fin n)
        (hk : CutGood gain ((weight ∘ σ) ∘ Equiv.swap k (virtualSlot v σ)) k (weight v)) :
        k ∈ S σ := by
      simpa [S] using (show swapVirtual v σ k ∈ goodAssignments gain weight v by
        rw [mem_goodAssignments, virtualSlot_swapVirtual]
        exact hk)
    have hsub : ({i, j} : Finset (Fin n)) ⊆ S σ := by
      simp [Finset.insert_subset_iff, hmem i hi, hmem j hj]
    simpa [hij] using Finset.card_le_card hsub
  have hl : 2 * Fintype.card (Equiv.Perm (Fin n)) ≤ E.card := by
    dsimp only [E]
    rw [Finset.card_sigma, Nat.mul_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ => (2 : ℕ)) (g := fun σ => (S σ).card) (fun σ _ => hS σ))
  let record (p : Σ _ : Equiv.Perm (Fin n), Fin n) :=
    (virtualSlot v p.1, swapVirtual v p.1 p.2)
  have hu : E.card ≤ ((Finset.univ : Finset (Fin n)).product (goodAssignments gain weight v)).card := by
    apply Finset.card_le_card_of_injOn record
    · intro p hp
      have hs := (Finset.mem_sigma.mp hp).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
    · intro p _ q _ h
      have hσ := congrArg (fun r => swapVirtual v r.2 r.1) h
      have hi := congrArg (fun r => virtualSlot v r.2) h
      simp only [record, swapVirtual_undo] at hσ
      simp only [record, virtualSlot_swapVirtual] at hi
      cases p
      cases q
      simp_all
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hu
  exact hl.trans hu

/-- A uniformly random slot-to-label permutation is good with probability at
least `2/n` under the fixed-gain, one-virtual-drop hypotheses. -/
theorem goodAssignments_density {n : ℕ} [NeZero n] (gain weight : Fin n → ℝ) (v : Fin n)
    (hn : 2 ≤ n) (hd : 0 ≤ weight v) (hg : ∀ j, 0 ≤ gain j)
    (hb : ∀ j, weight j ≤ weight v) (hD : weight v ≤ cycleDecline gain weight) :
    (2 : ℝ) / n ≤ ((goodAssignments gain weight v).card : ℝ) / Fintype.card (Equiv.Perm (Fin n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hn' hc, mul_comm _ (n : ℝ)]
  exact_mod_cast goodAssignments_card_bound gain weight v hn hd hg hb hD

end BFAbsolute.Head.Pivot
