import BFAbsolute.Head.DosaSgall

namespace BFAbsolute.DosaSgall

open scoped BigOperators

private theorem parity_floor_ge_min (x : ℝ) :
    min (1 / 10 : ℝ) ((3 / 5) * (x - 1 / 6)) ≤ bonusFloor x := le_max_right _ _

private theorem parity_floor_ge_tenth {x : ℝ} (hx : 1 / 3 ≤ x) :
    1 / 10 ≤ bonusFloor x :=
  (le_min le_rfl (by linarith only [hx])).trans (parity_floor_ge_min x)

/-- Replace the two ordinary incoming charges to collided two-bins
`{a,b}` and `{c,e}` with a joint charge. The row may reserve both `a,c`;
the two charges then use only the retained bonuses of `b,e`. The parameters
`u,v` bound deficits below two thirds of the second bin and its predecessor.
No assumption that a common-bin H witness is huge is used. -/
theorem parity_double_hit_joint_charge
    (p q a b c e d Δ u v bonusB bonusE : ℝ)
    (hΔ : Δ < 1 / 6) (hd : 1 / 2 - Δ ≤ d)
    (hRow : a + c + d ≤ 1) (hCross : 1 < a + b + c)
    (hp : 1 < p + a) (hq : 1 < q + c) (hqe : 1 < q + e)
    (hC : 2 / 3 - u ≤ c + e) (hQ : 2 / 3 - v ≤ q)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbonusB : bonusFloor b ≤ bonusB) (hbonusE : bonusFloor e ≤ bonusE) :
    2 - (6 / 5) * Δ - (3 / 5) * u - (6 / 5) * v ≤
      (6 / 5) * p + bonusB + ((6 / 5) * q + bonusE) := by
  have hb : 1 / 3 ≤ b := by linarith only [hΔ, hd, hRow, hCross]
  have hB := (parity_floor_ge_tenth hb).trans hbonusB
  by_cases hc : 1 / 3 ≤ c
  · have hp' : 5 / 6 - Δ < p := by linarith only [hp, hc, hd, hRow]
    by_cases hq' : 2 / 3 ≤ q
    · have hE : (3 / 5) * (5 / 6 - q) ≤ bonusE := by
        refine ((le_min ?_ ?_).trans (parity_floor_ge_min e)).trans hbonusE
        · linarith only [hq']
        · linarith only [hqe]
      linarith only [hB, hE, hp', hq', hu, hv]
    · have he : 1 / 3 ≤ e := by linarith only [hqe, hq']
      have hE := (parity_floor_ge_tenth he).trans hbonusE
      linarith only [hB, hE, hp', hQ, hu]
  · have hE : 1 / 10 - (3 / 5) * u ≤ bonusE := by
      refine ((le_min ?_ ?_).trans (parity_floor_ge_min e)).trans hbonusE
      · linarith only [hu]
      · linarith only [hC, hc]
    linarith only [hB, hE, hp, hq, hd, hRow, hv]

/-- If the untouched successor has rank four, the extra charge can be priced
by its whole volume rather than by the weaker `D.1` per-bin offset. -/
theorem parity_rank_four_volume_charge (p s bonus : ℝ)
    (hRefuse : 4 < 4 * p + s) (hbonus : (3 / 5) * s - 2 / 5 ≤ bonus) :
    1 + (3 / 10) * (s - 2 / 3) ≤ (6 / 5) * p + bonus := by
  linarith only [hRefuse, hbonus]

/-- Four-item refusals, summed on any ordered family of rank-four bins,
control its volume via the single possible deficit below four fifths. -/
theorem parity_rank_four_min_volume {ι : Type*} [LinearOrder ι]
    (T : Finset ι) (s : ι → ℝ)
    (hLower : ∀ i ∈ T, 2 / 3 ≤ s i)
    (hRef : ∀ i ∈ T, ∀ j ∈ T, i < j → 4 ≤ 4 * s i + s j) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 / 15 ∧
      (T.card : ℝ) * (4 / 5) + ((T.card : ℝ) - 5) * t / 4 ≤ ∑ i ∈ T, s i := by
  classical
  by_cases hAll : ∀ i ∈ T, (4 / 5 : ℝ) ≤ s i
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    simpa using Finset.sum_le_sum (s := T) (fun i hi => hAll i hi)
  · push_neg at hAll
    obtain ⟨i, hi, hilo⟩ := hAll
    let t : ℝ := 4 / 5 - s i
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hilo]
    have ht' : t ≤ 2 / 15 := by dsimp [t]; linarith only [hLower i hi]
    refine ⟨t, ht, ht', ?_⟩
    have hOthers : ∀ z ∈ T.erase i, 4 / 5 + t / 4 ≤ s z := by
      intro z hz
      obtain ⟨hne, hzT⟩ := Finset.mem_erase.mp hz
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hh := hRef z hzT i hi hlt
        dsimp [t]
        linarith only [hh]
      · have hh := hRef i hi z hzT hgt
        dsimp [t] at ht ⊢
        linarith only [hh, ht]
    have hs : ((T.erase i).card : ℝ) * (4 / 5 + t / 4) ≤ ∑ z ∈ T.erase i, s z := by
      simpa using Finset.sum_le_sum (s := T.erase i) hOthers
    have hc : ((T.erase i).card : ℝ) + 1 = T.card := by
      exact_mod_cast (Finset.card_erase_add_one hi)
    have he := Finset.sum_erase_add T s hi
    have hv : s i = 4 / 5 - t := by dsimp [t]; linarith
    rw [← hc]
    nlinarith only [hs, he, hv]

/-- A finite group with at most one light rank-four bin. The parameter `t`
is its deficit below four fifths, at most `2/15` if all these bins exceed
 two thirds. Each other bin pays at least a quarter of its deficit. -/
theorem parity_rank_four_group_gain (m : ℕ) (s t : ℝ)
    (hm : 3 ≤ m) (hm' : m ≤ 4) (ht' : t ≤ 2 / 15)
    (hs : (m : ℝ) * (4 / 5) + ((m : ℝ) - 5) * t / 4 ≤ s) :
    ((m : ℝ) - 1) / 20 ≤ (3 / 10) * (s - (m : ℝ) * (2 / 3)) := by
  have hm'' : m = 3 ∨ m = 4 := by omega
  rcases hm'' with rfl | rfl <;> norm_num at hs ⊢ <;> linarith only [hs, ht']

/-- The sharpened final-light budget in the only small cardinality branch.
Seven untouched earlier edges suffice even with three or four rank-four
successors, using their volume charges instead of the `D.1` quarter-rate. -/
theorem parity_last_light_seventeen_budget (j m : ℕ) (ε pay : ℝ)
    (hj : 7 ≤ j + m) (hm : m ≤ 4) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 6)
    (hD1 : ((j : ℝ) * (3 / 10) + (m : ℝ) * (3 / 20)) * ε ≤ pay)
    (hVol : 3 ≤ m → (j : ℝ) * ((3 / 10) * ε) + ((m : ℝ) - 1) / 20 ≤ pay) :
    (9 / 5) * ε ≤ pay := by
  by_cases h : 3 ≤ m
  · have hm' : m = 3 ∨ m = 4 := by omega
    have hvol := hVol h
    rcases hm' with rfl | rfl
    · have hj' : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
      have hh := mul_le_mul_of_nonneg_right hj' (show 0 ≤ (3 / 10) * ε by linarith)
      norm_num at hvol hh
      linarith only [hvol, hh, hε']
    · have hj' : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
      have hh := mul_le_mul_of_nonneg_right hj' (show 0 ≤ (3 / 10) * ε by linarith)
      norm_num at hvol hh
      linarith only [hvol, hh, hε']
  · have hj' : (7 : ℝ) ≤ (j : ℝ) + m := by exact_mod_cast hj
    have hm' : (m : ℝ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    have hcoef : (9 / 5 : ℝ) ≤ (j : ℝ) * (3 / 10) + (m : ℝ) * (3 / 20) := by
      linarith only [hj', hm']
    exact (mul_le_mul_of_nonneg_right hcoef hε).trans hD1

end BFAbsolute.DosaSgall
