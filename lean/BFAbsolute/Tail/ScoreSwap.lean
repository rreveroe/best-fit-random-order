import BFAbsolute.Tail.ScoreScale

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Prefix
open scoped BigOperators

noncomputable section

/-- Eligibility has a witness on at most four slots of its closed interval.
In particular, the gap between the seed and the target is not read. -/
private theorem waitingEligible_support {u : ℕ → CoreFlags} {a b : ℕ}
    (h : waitingEligible u a b) :
    ∃ S : Finset ℕ, S.card ≤ 4 ∧ (∀ t ∈ S, a ≤ t ∧ t ≤ b) ∧
      ∀ v : ℕ → CoreFlags, (∀ t ∈ S, u t = v t) → waitingEligible v a b := by
  rcases h with ⟨hab, hs, ht⟩ | ⟨hab, hw⟩
  · refine ⟨{a, b}, ?_, ?_, ?_⟩
    · have := Finset.card_insert_le a ({b} : Finset ℕ)
      simp only [Finset.card_singleton] at this
      omega
    · intro t ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> omega
    · intro v hv
      exact Or.inl ⟨hab, hv a (by simp) ▸ hs, hv b (by simp) ▸ ht⟩
  · refine ⟨{a, a + 1, a + 2, b}, ?_, ?_, ?_⟩
    · have h0 := Finset.card_insert_le a ({a + 1, a + 2, b} : Finset ℕ)
      have h1 := Finset.card_insert_le (a + 1) ({a + 2, b} : Finset ℕ)
      have h2 := Finset.card_insert_le (a + 2) ({b} : Finset ℕ)
      simp only [Finset.card_singleton] at h2
      omega
    · intro t ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> omega
    · intro v hv
      refine Or.inr ⟨hab, ?_⟩
      rw [← hv a (by simp), ← hv (a + 1) (by simp), ← hv (a + 2) (by simp), ← hv b (by simp)]
      exact hw

private def supportHit (S : Finset ℕ) (t : ℕ) : ℕ := if t ∈ S then 1 else 0

private theorem supportHit_union {A B : Finset ℕ} (hd : Disjoint A B) (t : ℕ) :
    supportHit (A ∪ B) t = supportHit A t + supportHit B t := by
  by_cases ha : t ∈ A <;> by_cases hb : t ∈ B
  · exact (Finset.disjoint_left.mp hd ha hb).elim
  all_goals simp [supportHit, Finset.mem_union, ha, hb]

/-- The union of the chosen supports accounts for deletion in any two altered
slots. In the inductive step the new support and the rest are disjoint. -/
private theorem IntervalPack.support {u : ℕ → CoreFlags} {n lo j : ℕ}
    (h : IntervalPack (waitingEligible u) n lo j) :
    ∃ S : Finset ℕ, S.card ≤ 4 * j ∧ (∀ t ∈ S, lo ≤ t ∧ t < n) ∧
      ∀ (v : ℕ → CoreFlags) (x y : ℕ), (∀ t, t ≠ x → t ≠ y → u t = v t) →
        ∃ k, IntervalPack (waitingEligible v) n lo k ∧
          j ≤ k + supportHit S x + supportHit S y := by
  induction h with
  | empty lo =>
    exact ⟨∅, by simp, by simp, fun v _ _ _ => ⟨0, .empty lo, Nat.zero_le _⟩⟩
  | @cons lo a b j ha hab hb he _ ih =>
    obtain ⟨A, hAc, hAb, hA⟩ := waitingEligible_support he
    obtain ⟨B, hBc, hBb, hB⟩ := ih
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun t hta htb => by
      have := (hAb t hta).2
      have := (hBb t htb).1
      omega
    refine ⟨A ∪ B, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd]
      omega
    · intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · exact ⟨ha.trans (hAb t ht).1, (hAb t ht).2.trans_lt hb⟩
      · refine ⟨?_, (hBb t ht).2⟩
        have := (hBb t ht).1
        omega
    · intro v x y hv
      obtain ⟨k, hk, hcount⟩ := hB v x y hv
      have hskip : lo ≤ b + 1 := by omega
      by_cases hx : x ∈ A
      · refine ⟨k, hk.lower_start hskip, ?_⟩
        rw [supportHit_union hd, supportHit_union hd, show supportHit A x = 1 by simp [supportHit, hx]]
        omega
      by_cases hy : y ∈ A
      · refine ⟨k, hk.lower_start hskip, ?_⟩
        rw [supportHit_union hd, supportHit_union hd, show supportHit A y = 1 by simp [supportHit, hy]]
        omega
      · have hv' := hA v (fun t ht => hv t (fun e => hx (e ▸ ht)) (fun e => hy (e ▸ ht)))
        refine ⟨k + 1, .cons ha hab hb hv' hk, ?_⟩
        rw [supportHit_union hd, supportHit_union hd]
        omega

namespace NearCell

variable {I : Instance} (e : NearCell I)

/-- The same size-based score as `suffixScore`, evaluated directly on the
projected core permutation. -/
def coreSuffixScore (ρ : Equiv.Perm (Core (I := I))) : ℕ :=
  blockScore (waitingEligible (e.slotFlags ρ))
    ((coreLabels I).card - e.suffixLength) e.suffixLength

/-- Fixed deterministic credit per packed interval, on the core permutation. -/
def coreScoreCredit (c : ℝ) (ρ : Equiv.Perm (Core (I := I))) : ℝ :=
  c * (e.coreSuffixScore ρ : ℝ)

theorem suffixScore_eq_coreSuffixScore (π : Order I) :
    e.suffixScore π = e.coreSuffixScore (projectOrder I (coreLabels I) π) := rfl

theorem scaledScore_eq_coreScoreCredit (a : ℝ) (π : Order I) :
    e.scaledScore a π = e.coreScoreCredit (e.scaleCredit a) (projectOrder I (coreLabels I) π) := rfl

private def slotNumber (i : Core (I := I)) : ℕ := ((coreLabels I).equivFin i).val

private theorem slotNumber_injective : Function.Injective (slotNumber (I := I)) :=
  (Fin.val_injective.comp (coreLabels I).equivFin.injective)

private theorem slotFlags_swap_of_ne (ρ : Equiv.Perm (Core (I := I))) (i j : Core (I := I))
    {t : ℕ} (hi : t ≠ slotNumber i) (hj : t ≠ slotNumber j) :
    e.slotFlags ρ t = e.slotFlags ((Equiv.swap i j).trans ρ) t := by
  unfold slotFlags coreSizeAt
  by_cases ht : t < (coreLabels I).card
  · simp only [dif_pos ht, Equiv.trans_apply]
    have hnum : slotNumber ((coreLabels I).equivFin.symm ⟨t, ht⟩) = t := by simp [slotNumber]
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => hi (hnum ▸ congrArg slotNumber h))
      (fun h => hj (hnum ▸ congrArg slotNumber h))]
  · simp [ht]

/-- One certificate works for all swaps at a fixed permutation. The positive
loss is bounded by the sum of the endpoint credits. -/
theorem coreScoreCredit_support (c : ℝ) (hc : 0 ≤ c) (ρ : Equiv.Perm (Core (I := I))) :
    ∃ S : Finset (Core (I := I)), S.card ≤ 4 * e.coreSuffixScore ρ ∧
      ∀ i j : Core (I := I),
        max (e.coreScoreCredit c ρ - e.coreScoreCredit c ((Equiv.swap i j).trans ρ)) 0 ≤
          (if i ∈ S then c else 0) + (if j ∈ S then c else 0) := by
  classical
  let n := (coreLabels I).card
  let lo := n - e.suffixLength
  have hn : lo + e.suffixLength = n := Nat.sub_add_cancel e.suffixLength_le
  have hopt (σ : Equiv.Perm (Core (I := I))) :
      IntervalPack (waitingEligible (e.slotFlags σ)) n lo (e.coreSuffixScore σ) ∧
        ∀ k, IntervalPack (waitingEligible (e.slotFlags σ)) n lo k → k ≤ e.coreSuffixScore σ := by
    have h := earliest_finish_optimal (waitingEligible (e.slotFlags σ)) (lo + e.suffixLength)
      lo e.suffixLength (by omega)
    change IntervalPack _ (lo + e.suffixLength) lo (e.coreSuffixScore σ) ∧
      (∀ k, IntervalPack _ (lo + e.suffixLength) lo k → k ≤ e.coreSuffixScore σ) at h
    rwa [hn] at h
  obtain ⟨T, hTc, _, hT⟩ := (hopt ρ).1.support
  let S : Finset (Core (I := I)) := Finset.univ.filter fun i => slotNumber i ∈ T
  have hmem (i : Core (I := I)) : i ∈ S ↔ slotNumber i ∈ T := by simp [S]
  have hSc : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn slotNumber (fun i hi => (hmem i).mp hi)
      slotNumber_injective.injOn
  refine ⟨S, hSc.trans hTc, ?_⟩
  intro i j
  let σ := (Equiv.swap i j).trans ρ
  obtain ⟨k, hk, hcount⟩ := hT (e.slotFlags σ) (slotNumber i) (slotNumber j)
    (fun _ hi hj => e.slotFlags_swap_of_ne ρ i j hi hj)
  have hK := (hopt σ).2 k hk
  have hY : e.coreSuffixScore ρ ≤ e.coreSuffixScore σ + supportHit T (slotNumber i) + supportHit T (slotNumber j) := by omega
  have hY' : (e.coreSuffixScore ρ : ℝ) ≤ (e.coreSuffixScore σ : ℝ) +
      (supportHit T (slotNumber i) : ℝ) + (supportHit T (slotNumber j) : ℝ) := by exact_mod_cast hY
  have hcredit (t : Core (I := I)) : c * (supportHit T (slotNumber t) : ℝ) =
      if t ∈ S then c else 0 := by
    by_cases ht : t ∈ S
    · simp [supportHit, ht, (hmem t).mp ht]
    · simp [supportHit, ht, mt (hmem t).mpr ht]
  apply max_le
  · change c * (e.coreSuffixScore ρ : ℝ) - c * (e.coreSuffixScore σ : ℝ) ≤ _
    rw [← hcredit, ← hcredit]
    calc
      _ ≤ c * ((e.coreSuffixScore σ : ℝ) + (supportHit T (slotNumber i) : ℝ) +
          (supportHit T (slotNumber j) : ℝ)) - c * (e.coreSuffixScore σ : ℝ) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hY' hc) _
      _ = _ := by ring
  · exact add_nonneg (by split <;> positivity) (by split <;> positivity)

/-- Ordered-pair square loss for the actual size-based suffix score, with
fixed credit in `[0,1]`. Every core slot participates in the sum. -/
theorem coreScoreCredit_swap_bound (c : ℝ) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (ρ : Equiv.Perm (Core (I := I))) :
    (∑ i : Core (I := I), ∑ j : Core (I := I),
      max (e.coreScoreCredit c ρ - e.coreScoreCredit c ((Equiv.swap i j).trans ρ)) 0 ^ 2) ≤
        8 * (Fintype.card (Core (I := I)) : ℝ) * e.coreScoreCredit c ρ +
          32 * (e.coreScoreCredit c ρ) ^ 2 := by
  classical
  obtain ⟨S, hSc, hS⟩ := e.coreScoreCredit_support c hc ρ
  let w (i : Core (I := I)) : ℝ := if i ∈ S then c else 0
  let F := e.coreScoreCredit c ρ
  let N : ℝ := Fintype.card (Core (I := I))
  have hw (i : Core (I := I)) : 0 ≤ w i := by dsimp [w]; split <;> positivity
  have hSc' : (S.card : ℝ) ≤ 4 * (e.coreSuffixScore ρ : ℝ) := by exact_mod_cast hSc
  have hsum : (∑ i, w i) ≤ 4 * F := by
    rw [show (∑ i, w i) = (S.card : ℝ) * c by
      simp only [w, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]]
    calc
      _ ≤ (4 * (e.coreSuffixScore ρ : ℝ)) * c := mul_le_mul_of_nonneg_right hSc' hc
      _ = _ := by unfold F coreScoreCredit; ring
  have hsq : (∑ i, w i ^ 2) ≤ 4 * F := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
    dsimp [w]
    split
    · nlinarith only [mul_nonneg hc (sub_nonneg.mpr hc₁)]
    · norm_num
  have hexpand : (∑ i, ∑ j, (w i + w j) ^ 2) =
      2 * N * (∑ i, w i ^ 2) + 2 * (∑ i, w i) ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [N]
    ring
  calc
    _ ≤ ∑ i, ∑ j, (w i + w j) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact pow_le_pow_left₀ (le_max_right _ _) (hS i j) 2
    _ = 2 * N * (∑ i, w i ^ 2) + 2 * (∑ i, w i) ^ 2 := hexpand
    _ ≤ 2 * N * (4 * F) + 2 * (4 * F) ^ 2 := by
      refine add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity)) ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i) hsum 2) (by norm_num)
    _ = _ := by change _ = 8 * N * F + 32 * F ^ 2; ring

end NearCell

end

end BFAbsolute.Tail
