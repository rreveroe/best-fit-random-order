import BFAsymptotic.HighInventory
import BFAsymptotic.StoppedInventory
import BFAsymptotic.ReplicaRefinement

namespace BFAsymptotic
open CycleLaw

noncomputable def replicaLetterLaw : CycleLaw ReplicaType where
  weight := replicaProb
  nonneg a := (replica_prob_mass.1 a).le
  summable := Summable.of_finite
  total := by rw [tsum_fintype]; exact replica_prob_mass.2

private lemma sum_replica_cases (f g₀ g₁ : ℝ) :
    (∑ a : ReplicaType, replicaProb a * (match a with
      | .inl _ => f
      | .inr (_,false) => g₀
      | .inr (_,true) => g₁)) = (8*f+10*g₀+5*g₁)/23 := by
  classical
  have sumBool (f : Bool → ℝ) : ∑ b, f b = f false+f true := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    simp
  rw [Fintype.sum_sum_type]
  conv_lhs =>
    congr
    · rw [Fintype.sum_prod_type]
    · rw [Fintype.sum_prod_type]
  simp only [sumBool,replicaProb,batchWeight]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- L3-E-HIGH-ONE. Actual six-class probabilities pay the local high
inventory inequality. Refinement can depend on hidden layers and state:
only the proved branch-wise bounds on `CoarseStep` are used. -/
theorem replica_high_one_step (s : List CoarseAtom) (t : ReplicaType → List CoarseAtom) (o : ReplicaType → ℕ)
    (h : ∀ a, CoarseStep (letterClass (replicaLetter a)) s (t a) (o a))
    (hhigh : .mixed ∈ s) :
    (101/100 : ℝ) * replicaLetterLaw.average (fun a => (5/4 : ℝ)^inventory (t a)) ≤ (5/4 : ℝ)^inventory s := by
  let r : ℝ := 5/4
  let B := r^inventory s
  let f (a : ReplicaType) : ℝ := match a with
    | .inl _ => B/r
    | .inr (_,false) => B
    | .inr (_,true) => B*r
  have r1 : 1 ≤ r := by norm_num [r]
  have r0 : 0 < r := by norm_num [r]
  have hf (a : ReplicaType) : r^inventory (t a) ≤ f a := by
    cases a with
    | inl z =>
      obtain ⟨j,b⟩ := z
      have he := h (.inl (j,b))
      cases b
      all_goals
        simp only [replicaLetter,letterClass] at he
        have h' := inventory_inner_decrease _ he hhigh
        change r^inventory (t _) ≤ B/r
        dsimp [B]
        rw [← h',pow_succ,mul_div_cancel_right₀ _ r0.ne']
    | inr z =>
      obtain ⟨j,b⟩ := z
      cases b with
      | false => exact pow_le_pow_right₀ r1 (inventory_outer_small_nonincrease (h (.inr (j,false))))
      | true =>
        have hl := pow_le_pow_right₀ r1 (inventory_outer_large_increase_le_one (h (.inr (j,true))))
        rw [pow_succ] at hl
        exact hl
  have hh := replicaLetterLaw.average_le hf Summable.of_finite Summable.of_finite
  have hbound : replicaLetterLaw.average f = (8*(B/r)+10*B+5*(B*r))/23 := by
    unfold average
    rw [tsum_fintype]
    exact sum_replica_cases (B/r) B (B*r)
  rw [hbound] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 101/100)).trans ?_
  have hB : 0 ≤ B := pow_nonneg r0.le _
  change (101/100:ℝ)*((8*(B/r)+10*B+5*(B*r))/23) ≤ B
  norm_num [r] at *
  linarith only [hB]

/-- L3-E-HIGH-STOP. For any refined deterministic transition (for example
an exact state retaining additional layer information), the stopped high
excursion estimate holds uniformly in the truncation horizon. -/
theorem replica_high_truncated_exit {X : Type*} (next : X → ReplicaType → X) (view : X → List CoarseAtom)
    (step_witness : ∀ s a, ∃ o : ℕ, CoarseStep (letterClass (replicaLetter a)) (view s) (view (next s a)) o)
    (n : ℕ) (s : X) :
    (replicaLetterLaw.iid n).average (fun w => (101/100 : ℝ)^
      truncatedExit next (fun s => CoarseAtom.mixed ∈ view s) n s w) ≤ (5/4 : ℝ)^inventory (view s) := by
  apply truncated_exit_moment_le _ _ _ _ (by norm_num)
  · intro z; exact one_le_pow₀ (by norm_num)
  · intro z hz
    exact replica_high_one_step (view z) (fun a => view (next z a))
      (fun a => Classical.choose (step_witness z a)) (fun a => Classical.choose_spec (step_witness z a)) hz

/-- The ordinary drift is 3/23 toward the exit; this controls the
potential continuation debit used by the signed-reward certificate. -/
theorem replica_high_additive_drift (s : List CoarseAtom) (t : ReplicaType → List CoarseAtom) (o : ReplicaType → ℕ)
    (h : ∀ a, CoarseStep (letterClass (replicaLetter a)) s (t a) (o a))
    (hhigh : .mixed ∈ s) :
    replicaLetterLaw.average (fun a => (inventory (t a) : ℝ)) + 3/23 ≤ inventory s := by
  let B : ℝ := inventory s
  let f (a : ReplicaType) : ℝ := match a with
    | .inl _ => B-1
    | .inr (_,false) => B
    | .inr (_,true) => B+1
  have hf (a : ReplicaType) : (inventory (t a) : ℝ) ≤ f a := by
    cases a with
    | inl z =>
      obtain ⟨j,b⟩ := z
      have he := h (.inl (j,b))
      cases b with
      | false =>
        simp only [replicaLetter,letterClass] at he
        have hh := inventory_inner_decrease _ he hhigh
        have hc : (inventory (t (.inl (j,false))) : ℝ)+1 = B := by dsimp only [B]; exact_mod_cast hh
        change _ ≤ B-1
        linarith only [hc]
      | true =>
        simp only [replicaLetter,letterClass] at he
        have hh := inventory_inner_decrease _ he hhigh
        have hc : (inventory (t (.inl (j,true))) : ℝ)+1 = B := by dsimp only [B]; exact_mod_cast hh
        change _ ≤ B-1
        linarith only [hc]
    | inr z =>
      obtain ⟨j,b⟩ := z
      cases b with
      | false =>
        change _ ≤ (inventory s : ℝ)
        exact_mod_cast (inventory_outer_small_nonincrease (h (.inr (j,false))))
      | true =>
        change _ ≤ (inventory s : ℝ)+1
        exact_mod_cast (inventory_outer_large_increase_le_one (h (.inr (j,true))))
  have hbound : replicaLetterLaw.average f = (8*(B-1)+10*B+5*(B+1))/23 := by
    unfold average
    rw [tsum_fintype]
    exact sum_replica_cases (B-1) B (B+1)
  have hh := replicaLetterLaw.average_le hf Summable.of_finite Summable.of_finite
  rw [hbound] at hh
  change _ ≤ B
  linarith only [hh]

/-- The signature used for finite horizons before taking the high exit
limit. It applies to the exact lifted physical run by its step simulation. -/
theorem replica_high_truncated_mean {X : Type*} (next : X → ReplicaType → X) (view : X → List CoarseAtom)
    (step_witness : ∀ s a, ∃ o : ℕ, CoarseStep (letterClass (replicaLetter a)) (view s) (view (next s a)) o)
    (n : ℕ) (s : X) :
    (3/23 : ℝ) * (replicaLetterLaw.iid n).average (fun w => (truncatedExit next (fun s => CoarseAtom.mixed ∈ view s) n s w : ℝ)) ≤ inventory (view s) := by
  apply truncated_exit_mean_mul_le _ _ _ _
  · intro z; exact Nat.cast_nonneg _
  · intro z hz
    exact replica_high_additive_drift (view z) (fun a => view (next z a))
      (fun a => Classical.choose (step_witness z a)) (fun a => Classical.choose_spec (step_witness z a)) hz

end BFAsymptotic
