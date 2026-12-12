import BFAbsolute.Tail.WindowEntropy
import BFAbsolute.Tail.Bits

namespace BFAbsolute.Tail

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Preserve an allowed nonneutral mass and send each rejected label to the
neutral role on the same slot. -/
def keepMass (q : C → ℝ) (neutral c : C) : ℝ := if c = neutral then 0 else q c

def thinJoint (p q : C → ℝ) (neutral a b : C) : ℝ :=
  (if b = a then keepMass q neutral a else 0) +
    (if b = neutral then p a - keepMass q neutral a else 0)

private theorem thinJoint_nonneg (p q : C → ℝ) (neutral : C) (hp : IsLaw p) (hq : IsLaw q)
    (hle : ∀ a ≠ neutral, q a ≤ p a) (a b : C) : 0 ≤ thinJoint p q neutral a b := by
  have h₁ : 0 ≤ keepMass q neutral a := by
    by_cases h : a = neutral
    · simp [keepMass, h]
    · simpa [keepMass, h] using hq.1 a
  have h₂ : keepMass q neutral a ≤ p a := by
    by_cases h : a = neutral
    · simpa [keepMass, h] using hp.1 a
    · simpa [keepMass, h] using hle a h
  unfold thinJoint
  split_ifs <;> linarith only [h₁, h₂]

private theorem thinJoint_sum_right (p q : C → ℝ) (neutral a : C) :
    ∑ b, thinJoint p q neutral a b = p a := by
  unfold thinJoint
  simp [Finset.sum_add_distrib]

private theorem sum_keepMass (q : C → ℝ) (neutral : C) (hq : IsLaw q) :
    (∑ a, keepMass q neutral a) = 1 - q neutral := by
  have hz : keepMass q neutral neutral = 0 := by simp [keepMass]
  have he : (∑ a ∈ Finset.univ.erase neutral, keepMass q neutral a) = ∑ a ∈ Finset.univ.erase neutral, q a := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [keepMass, (Finset.mem_erase.mp hi).1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ neutral), hz, add_zero, he]
  have h := Finset.sum_erase_add Finset.univ q (Finset.mem_univ neutral)
  linarith only [h, hq.2]

private theorem thinJoint_sum_left (p q : C → ℝ) (neutral b : C) (hp : IsLaw p) (hq : IsLaw q) :
    ∑ a, thinJoint p q neutral a b = q b := by
  unfold thinJoint
  rw [Finset.sum_add_distrib]
  by_cases h : b = neutral
  · subst b
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_sub_distrib, hp.2, sum_keepMass q neutral hq]
    simp [keepMass]
  · simp [h, keepMass]

/-- Independence is used only for the role word on the iid side of the
entropy inequality. The joint mass is a product, with the two exact marginals. -/
theorem iid_neutralization_mono {m : ℕ} (p q : C → ℝ) (neutral : C) (hp : IsLaw p) (hq : IsLaw q)
    (hle : ∀ a ≠ neutral, q a ≤ p a) (F : (Fin m → C) → ℝ)
    (hm : ∀ u v : Fin m → C, (∀ j, v j = u j ∨ v j = neutral) → F u ≤ F v) :
    (∑ u, iidMass p u * F u) ≤ ∑ v, iidMass q v * F v := by
  let D (u v : Fin m → C) : ℝ := ∏ j, thinJoint p q neutral (u j) (v j)
  have hD (u v : Fin m → C) : 0 ≤ D u v := Finset.prod_nonneg fun i _ => thinJoint_nonneg p q neutral hp hq hle _ _
  have hR (u : Fin m → C) : ∑ v, D u v = iidMass p u := by
    unfold iidMass
    change (∑ v : Fin m → C, ∏ j, thinJoint p q neutral (u j) (v j)) = _
    rw [← Fintype.prod_sum (fun j c => thinJoint p q neutral (u j) c)]
    simp only [thinJoint_sum_right]
  have hL (v : Fin m → C) : ∑ u, D u v = iidMass q v := by
    unfold iidMass
    change (∑ u : Fin m → C, ∏ j, thinJoint p q neutral (u j) (v j)) = _
    rw [← Fintype.prod_sum (fun j c => thinJoint p q neutral c (v j))]
    simp only [thinJoint_sum_left _ _ _ _ hp hq]
  have hterm (u v : Fin m → C) : D u v * F u ≤ D u v * F v := by
    by_cases hz : D u v = 0
    · simp [hz]
    · refine mul_le_mul_of_nonneg_left (hm u v fun j => ?_) (hD u v)
      by_contra! h
      have h0 : thinJoint p q neutral (u j) (v j) = 0 := by simp [thinJoint, h.1, h.2]
      exact hz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  calc
    _ = ∑ u : Fin m → C, ∑ v : Fin m → C, D u v * F u := by
      simp only [← Finset.sum_mul, hR]
    _ ≤ ∑ u : Fin m → C, ∑ v : Fin m → C, D u v * F v :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
    _ = ∑ v : Fin m → C, ∑ u : Fin m → C, D u v * F v := Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_mul, hL]

/-- Roles left neutral in place can only decrease the waiting score, so they
can only raise the negative-tilt moment. -/
theorem table_tilt_le_thinned {m : ℕ} (p q : Fin 6 → ℝ) (hp : IsLaw p) (hq : IsLaw q)
    (hle : ∀ a ≠ (5 : Fin 6), q a ≤ p a) (z : Regime) :
    tiltMoment (iidMass p) (5 / 6)
      (fun w : Fin m → Fin 6 => BFAbsolute.Cert.hitCount (BFAbsolute.Cert.tableStep z) m w WaitingBits.empty) ≤
    tiltMoment (iidMass q) (5 / 6)
      (fun w : Fin m → Fin 6 => BFAbsolute.Cert.hitCount (BFAbsolute.Cert.tableStep z) m w WaitingBits.empty) := by
  unfold tiltMoment
  apply iid_neutralization_mono p q 5 hp hq hle
  intro u v h
  let u₀ (j : ℕ) := if hj : j < m then u ⟨j, hj⟩ else (5 : Fin 6)
  let v₀ (j : ℕ) := if hj : j < m then v ⟨j, hj⟩ else (5 : Fin 6)
  have hu : (fun j : Fin m => u₀ j.val) = u := by funext j; simp [u₀, j.isLt]
  have hv : (fun j : Fin m => v₀ j.val) = v := by funext j; simp [v₀, j.isLt]
  change (5 / 6 : ℝ) ^ BFAbsolute.Cert.hitCount (BFAbsolute.Cert.tableStep z) m u WaitingBits.empty ≤
    (5 / 6 : ℝ) ^ BFAbsolute.Cert.hitCount (BFAbsolute.Cert.tableStep z) m v WaitingBits.empty
  rw [← hu, ← hv, BFAbsolute.Cert.table_hits_eq_optimal z u₀ m, BFAbsolute.Cert.table_hits_eq_optimal z v₀ m]
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have hh (j : ℕ) : (roleFlags z (BFAbsolute.Cert.roleEquiv (v₀ j))).subflags (roleFlags z (BFAbsolute.Cert.roleEquiv (u₀ j))) := by
    by_cases hj : j < m
    · rcases h ⟨j, hj⟩ with he | he
      · simp only [u₀, v₀, dif_pos hj, he]
        exact ⟨id, id, id, id, id⟩
      · have hf : BFAbsolute.Cert.roleEquiv (5 : Fin 6) = .neutral := rfl
        simp [v₀, hj, he, hf, roleFlags, CoreFlags.subflags]
    · simp only [u₀, v₀, dif_neg hj]
      exact ⟨id, id, id, id, id⟩
  simpa only [Nat.sub_zero] using waiting_score_mono hh m 0

end

end BFAbsolute.Tail
