import BFAbsolute.Rank78.Augmentation
import BFAbsolute.Rank78.FeeWeights

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Prefix BFAbsolute.Cut

noncomputable section

/-- An integer total can be distributed over the actual rows without
exceeding any row's available deficit. No relaxation to fractional rows. -/
theorem exists_nat_allocation {A : Type*} [DecidableEq A] (S : Finset A) (cap : A → ℕ) (R : ℕ)
    (h : R ≤ ∑ a ∈ S, cap a) :
    ∃ r : A → ℕ, (∀ a ∈ S, r a ≤ cap a) ∧ (∑ a ∈ S, r a) = R := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    have hR : R = 0 := by simpa using h
    exact ⟨fun _ => 0, by simp, by simp [hR]⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha] at h
    let pay := min R (cap a)
    have hp : pay ≤ R := min_le_left _ _
    have hpc : pay ≤ cap a := min_le_right _ _
    have htail : R-pay ≤ ∑ i ∈ S, cap i := by
      dsimp only [pay]
      omega
    obtain ⟨r,hr,hs⟩ := ih (R-pay) htail
    let s := Function.update r a pay
    refine ⟨s, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst i; simpa only [s, Function.update_self] using hpc
      · have hne : i ≠ a := fun e => ha (e ▸ hi)
        simpa only [s, Function.update_of_ne hne] using hr i hi
    · rw [Finset.sum_insert ha, show s a = pay by simp [s]]
      have he : ∑ i ∈ S, s i = ∑ i ∈ S, r i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ a := by intro e; subst i; exact ha hi
        exact Function.update_of_ne hne pay r
      rw [he,hs]
      omega

theorem choose_retained_deficits (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) {R : ℕ} (hR : R ≤ D I) :
    ∃ r : Fin (opt I) → ℕ, (∀ j, r j ≤ rowMissing f j) ∧ (∑ j, r j) = R := by
  rw [← sum_rowMissing I f hf] at hR
  obtain ⟨r,hr,hs⟩ := exists_nat_allocation Finset.univ (rowMissing f) R hR
  exact ⟨r,fun j => hr j (Finset.mem_univ j),hs⟩

theorem base_negPart_le_units {s : ℝ} (hs : 0 < s) :
    Prefix.negPart (baseFeeWeight s) ≤ (priceUnits (1/4) s : ℝ) := by
  unfold Prefix.negPart baseFeeWeight priceUnits
  by_cases hsmall : s ≤ 1/4
  · rw [if_pos hsmall]
    push_cast
    exact max_le (by linarith only [hs]) le_rfl
  · rw [if_neg hsmall]
    have h := lt_of_not_ge hsmall
    by_cases hhalf : s ≤ 1/2
    · rw [if_pos hhalf]
      push_cast
      exact max_le (by linarith only [h]) (by norm_num)
    · rw [if_neg hhalf]
      have hh := lt_of_not_ge hhalf
      push_cast
      exact max_le (by linarith only [hh]) (by norm_num)

theorem uncharged_raw_box (I : Instance) (a : Label I) :
    -2 ≤ extraRaw I (fun _ => 0) a ∧ extraRaw I (fun _ => 0) a ≤ 2 := by
  unfold extraRaw units priceUnits
  rw [add_zero]
  have h0 := I.size_pos a
  have h1 := I.size_le_one a
  by_cases h : I.size a ≤ 1/4
  · rw [if_pos h]; push_cast; constructor <;> linarith only [h0,h]
  · rw [if_neg h]
    have hg := lt_of_not_ge h
    by_cases hh : I.size a ≤ 1/2
    · rw [if_pos hh]; push_cast; constructor <;> linarith only [hg,hh]
    · rw [if_neg hh]; push_cast; have hh' := lt_of_not_ge hh; constructor <;> linarith only [hh',h1]

/-- Uncharged row profile with exact retained size, pointwise prefix
coverage and the negative mass needed for its separate peak comparator. -/
theorem uncharged_row_profile (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) (r : Fin (opt I) → ℕ) (hr : ∀ j, r j ≤ rowMissing f j)
    (j : Fin (opt I)) :
    let w (a : Option (RowLabel f j ⊕ Fin 4)) := augWeights I f (fun _ => 0) r ⟨j,a⟩
    (∀ a, -2 ≤ w a ∧ w a ≤ 2) ∧ (∑ a, w a) = -1 + 3*(r j : ℝ) ∧
    (∑ a, Prefix.posPart (w a)) ≤ 2+2*(r j : ℝ) ∧
    (∑ a, Prefix.negPart (w a)) ≤ 3-(r j : ℝ) := by
  let b := fun a : RowLabel f j => extraRaw I (fun _ => 0) a.val
  have hs := sum_extraRaw_row I f hf (fun _ => 0) j
  simp only [Finset.sum_const_zero, add_zero] at hs
  have H := rowWeight_profile b (rowLoad I f j) (rowMissing f j) (r j) 0
    ⟨rowLoad_nonneg' I f j,hf j⟩ ⟨Nat.cast_nonneg _,by exact_mod_cast hr j⟩ le_rfl
    (by simpa only [b, add_zero] using hs) (fun a => uncharged_raw_box I a.val)
  let w (a : Option (RowLabel f j ⊕ Fin 4)) := augWeights I f (fun _ => 0) r ⟨j,a⟩
  change (∀ a, -2 ≤ w a ∧ w a ≤ 2) ∧ _
  have hm : (∑ a : RowLabel f j, Prefix.negPart (b a)) ≤ 3 - (r j : ℝ) := by
    have hparts := Finset.sum_le_sum (s := (Finset.univ : Finset (RowLabel f j)))
      (fun a _ => show Prefix.negPart (b a) ≤ (units I a.val : ℝ) by
        simpa only [b, extraRaw, baseFeeWeight, add_zero] using base_negPart_le_units (I.size_pos a.val))
    have hU₀ := rowMissing_add_units I f hf j
    have hU : ((∑ a : RowLabel f j, units I a.val : ℕ) : ℝ) + rowMissing f j = 3 := by
      rw [← Nat.cast_add, hU₀]
      norm_num
    rw [← Nat.cast_sum] at hparts
    have hR : (r j : ℝ) ≤ rowMissing f j := by exact_mod_cast hr j
    linarith only [hparts,hU,hR]
  have htotal : (∑ a, w a) = -1 + 3*(r j : ℝ) := by simpa only [add_zero] using H.2.1
  have hp : ∑ a, Prefix.posPart (w a) ≤ 2+2*(r j : ℝ) := by
    have he : (∑ a, Prefix.posPart (w a)) = Prefix.posPart ((∑ a, Prefix.negPart (b a))-1+3*(r j : ℝ)) :=
      by simpa only [add_zero] using H.2.2
    rw [he]
    apply max_le
    · linarith only [hm]
    · have h0 : (0 : ℝ) ≤ r j := Nat.cast_nonneg _
      linarith only [h0]
  have hn := sum_signed_parts w
  rw [htotal] at hn
  exact ⟨H.1, htotal, hp, by linarith only [hn,hp]⟩

end

end BFAbsolute.Rank78
