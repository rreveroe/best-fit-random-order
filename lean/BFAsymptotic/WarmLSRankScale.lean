import BFAsymptotic.WarmRelativeOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BFAsymptotic.WarmSampling

/-- An earlier rank group's slot can serve a later rank group's demand.
The demand only has to fit its own offline partner; the comparison
matching is free to reassign it, including when slot widths tie. -/
theorem earlier_rank_fits {a : ℕ} (room need : Fin a → ℝ) (hroom : Antitone room)
    (hmatch : ∀ j, need j ≤ room j) (q : ℕ) {i j : Fin a}
    (hgroup : i.val / q < j.val / q) : need j ≤ room i := by
  have hij : i ≤ j := by
    by_contra! h
    have hle : j.val ≤ i.val := h.le
    exact (not_lt_of_ge (Nat.div_le_div_right hle)) hgroup
  exact (hmatch j).trans (hroom hij)

theorem rank_drop_two (a q : ℕ) (hq : 0 < q) : a ≤ (a/q-1)*q+2*q := by
  have hrem := Nat.mod_lt a hq
  have he := Nat.mod_add_div a q
  rw [mul_comm q] at he
  by_cases hk : a/q = 0
  · simp [hk] at he ⊢
    omega
  · have hstep : (a/q-1)*q+q = (a/q)*q := by
      rw [← Nat.succ_mul]
      exact congrArg (fun b : ℕ => b*q) (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk))
    omega

/-- Arithmetic of rank grouping: the two unused end groups and every
adjacent interface's square-root deficit fit the uniform a^(2/3) scale.
The case of no LS pairs returns a valid positive width without division
by a or counting an original partner. -/
theorem rankGroup_width_bound (a : ℕ) : ∃ q : ℕ, 0 < q ∧
    (a:ℝ)-((a/q-1:ℕ):ℝ)*(q:ℝ)+12*((a/q-1:ℕ):ℝ)*Real.sqrt (1+(q:ℝ)) ≤
      20*(1+(a:ℝ)^(2/3:ℝ)) := by
  by_cases hzero : a = 0
  · subst a
    refine ⟨1,by decide,?_⟩
    norm_num [Real.zero_rpow]
  have ha : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  let x := (a:ℝ)^(2/3:ℝ)
  let y := (a:ℝ)^(1/3:ℝ)
  let q := ⌈x⌉₊
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hy : 0 ≤ y := Real.rpow_nonneg ha.le _
  have hq : 0 < q := by
    have hr := hx.trans_le (Nat.le_ceil x)
    exact_mod_cast hr
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hy₂ : y^2 = x := by
    change ((a:ℝ)^(1/3:ℝ))^2 = (a:ℝ)^(2/3:ℝ)
    rw [pow_two,← Real.rpow_add ha]
    norm_num
  have hxy : x*y = a := by
    change (a:ℝ)^(2/3:ℝ)*(a:ℝ)^(1/3:ℝ) = a
    rw [← Real.rpow_add ha]
    norm_num
  have hyq : y ≤ Real.sqrt (q:ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hy₂,Real.sq_sqrt hqr.le]
    exact Nat.le_ceil x
  have hM : (a:ℝ) ≤ x*Real.sqrt (q:ℝ) := by rw [← hxy]; exact mul_le_mul_of_nonneg_left hyq hx.le
  let k := a/q-1
  have hkq : (k:ℝ)*(q:ℝ) ≤ a := by
    have hn : k*q ≤ a := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
    exact_mod_cast hn
  have hk := le_trans hkq hM
  have hkr : (k:ℝ)*Real.sqrt (q:ℝ) ≤ x := by
    have hsq := Real.sq_sqrt hqr.le
    have hpos := Real.sqrt_pos.2 hqr
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    rw [mul_assoc,← pow_two,hsq]
    exact hk
  have hrad : Real.sqrt (1+(q:ℝ)) ≤ (3/2:ℝ)*Real.sqrt (q:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hqr.le]
    nlinarith only [hq₁]
  have hdef : (a:ℝ)-(k:ℝ)*(q:ℝ) ≤ 2*(q:ℝ) := by
    have h : (a:ℝ) ≤ (k:ℝ)*(q:ℝ)+2*(q:ℝ) := by exact_mod_cast rank_drop_two a q hq
    linarith only [h]
  have hceil := Nat.ceil_lt_add_one hx.le
  have hr := mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg (α:=ℝ) k)
  exact ⟨q,hq,by change (a:ℝ)-(k:ℝ)*(q:ℝ)+12*(k:ℝ)*Real.sqrt (1+(q:ℝ)) ≤ 20*(1+x); linarith only [hr,hdef,hceil,hkr]⟩

end BFAsymptotic.WarmSampling
