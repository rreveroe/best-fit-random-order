import BFAsymptotic.WarmSSCalendar

namespace BFAsymptotic.WarmSampling

noncomputable section

def harmonicReal (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 1/((j:ℝ)+1)

private theorem harmonic_le_log_succ (k : ℕ) :
    harmonicReal (k+1) ≤ 1+Real.log (k+1:ℕ) := by
  induction k with
  | zero => norm_num [harmonicReal]
  | succ k ih =>
    unfold harmonicReal at ih ⊢
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have h₁ : 0 < (k:ℝ)+1 := by positivity
    have h₂ : 0 < (k:ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [Real.log_div h₁.ne' h₂.ne'] at h
    have he : ((k:ℝ)+1)/((k:ℝ)+1+1)-1 = -(1/((k:ℝ)+1+1)) := by
      field_simp [h₂.ne']; ring
    rw [he] at h
    linarith only [ih,h]

private theorem log_le_eighth_power (x : ℝ) (hx : 1 ≤ x) :
    1+Real.log x ≤ 9*x^(1/8:ℝ) := by
  have hp : 0 < x := zero_lt_one.trans_le hx
  have ht := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/8:ℝ))
  rw [Real.log_rpow hp] at ht
  have ho : 1 ≤ x^(1/8:ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith only [ht,ho]

/-- Arithmetic of the complete deterministic calendar: exact LS end/loss
budget, summed numbered SS losses, collisions, the remaining CDF budget,
and boundary and tail debits have a uniform m^(7/8) bound. `drift`
is the already-averaged, mass-weighted CDF error. Neither a number of
sizes nor a number of old boxes appears anywhere in this bound. -/
theorem uniform_calendar_remainder (m : ℕ) (hm : 0 < m) (drift K : ℝ)
    (hK : 0 ≤ K) (hdrift : drift ≤ K*Real.sqrt (m:ℝ)) :
    let H := ⌈(m:ℝ)^(3/8:ℝ)⌉₊
    let g := ⌈(H:ℝ)^(2/3:ℝ)⌉₊
    let B := m/H
    20*(1+(m:ℝ)^(2/3:ℝ)) + (B:ℝ)*(2*g+25*((H:ℝ)/g+1)*Real.sqrt (g:ℝ))+
      2*(H:ℝ)^2*harmonicReal B+drift+(H:ℝ)+4*((B:ℝ)+1)+4 ≤
      (200+K)*(1+(m:ℝ)^(7/8:ℝ)) := by
  let x := (m:ℝ)^(3/8:ℝ)
  let t := (m:ℝ)^(1/8:ℝ)
  let M := (m:ℝ)^(7/8:ℝ)
  let H := ⌈x⌉₊
  let a := (H:ℝ)^(2/3:ℝ)
  let b := (H:ℝ)^(1/3:ℝ)
  let g := ⌈a⌉₊
  let B := m/H
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  have hx : 1 ≤ x := Real.one_le_rpow hm' (by norm_num)
  have ht : 0 < t := Real.rpow_pos_of_pos hmp _
  have hM : 0 ≤ M := Real.rpow_nonneg hmp.le _
  have hH : x ≤ (H:ℝ) := Nat.le_ceil _
  have hH' : (H:ℝ) ≤ 2*x := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ x from by linarith)
    linarith only [hh,hx]
  have hH1 : 1 ≤ (H:ℝ) := hx.trans hH
  have hHp : 0 < (H:ℝ) := zero_lt_one.trans_le hH1
  have hga : a ≤ (g:ℝ) := Nat.le_ceil _
  have ha : 1 ≤ a := Real.one_le_rpow hH1 (by norm_num)
  have hga' : (g:ℝ) ≤ 2*a := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ a from by linarith)
    linarith only [hh,ha]
  have hg1 : 1 ≤ (g:ℝ) := ha.trans hga
  have hgp : 0 < (g:ℝ) := zero_lt_one.trans_le hg1
  have hsg : 0 < Real.sqrt (g:ℝ) := Real.sqrt_pos.2 hgp
  have hsg2 := Real.sq_sqrt hgp.le
  have hB : (B:ℝ)*(H:ℝ) ≤ m := by exact_mod_cast Nat.div_mul_le_self m H
  have hb : t ≤ b := by
    have he : t = x^(1/3:ℝ) := by
      dsimp [t,x]; rw [← Real.rpow_mul hmp.le]; norm_num
    rw [he]
    exact Real.rpow_le_rpow (by linarith) hH (by norm_num)
  have hbb : b^2 = a := by
    dsimp [b,a]
    rw [pow_two,← Real.rpow_add hHp]
    norm_num
  have hab : a*b = H := by
    dsimp [a,b]
    rw [← Real.rpow_add hHp]
    norm_num
  have hab' : b ≤ Real.sqrt (g:ℝ) := by
    apply le_of_sq_le_sq _ hsg.le
    rw [hbb,hsg2]
    exact hga
  have hMt : M*t = m := by
    dsimp [M,t]
    rw [← Real.rpow_add hmp]
    norm_num
  have hratio : (m:ℝ)/Real.sqrt (g:ℝ) ≤ M := by
    apply (div_le_iff₀ hsg).2
    rw [← hMt]
    exact mul_le_mul_of_nonneg_left (hb.trans hab') hM
  have hBg : (B:ℝ)*(g:ℝ) ≤ 2*M := by
    apply (mul_le_mul_iff_of_pos_right ht).mp
    calc
      ((B:ℝ)*(g:ℝ))*t ≤ ((B:ℝ)*(g:ℝ))*b := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ ((B:ℝ)*(2*a))*b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hga' (by positivity)) (ht.le.trans hb)
      _ = 2*((B:ℝ)*(H:ℝ)) := by rw [show (B:ℝ)*(2*a)*b = 2*((B:ℝ)*(a*b)) by ring,hab]
      _ ≤ (2*M)*t := by rw [mul_assoc,hMt]; exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hBhalf : (B:ℝ)*((H:ℝ)/g+1)*Real.sqrt (g:ℝ) ≤ 3*M := by
    have hs : Real.sqrt (g:ℝ) ≤ g := by
      apply le_of_sq_le_sq _ hgp.le
      rw [hsg2]
      nlinarith only [hg1,mul_nonneg hgp.le (sub_nonneg.mpr hg1)]
    have hs' : (H:ℝ)/g*Real.sqrt (g:ℝ) = (H:ℝ)/Real.sqrt (g:ℝ) := by
      calc
        _ = (H:ℝ)/(Real.sqrt (g:ℝ))^2*Real.sqrt (g:ℝ) := by rw [hsg2]
        _ = _ := by field_simp [hsg.ne']
    have ht₁ : (B:ℝ)*((H:ℝ)/Real.sqrt (g:ℝ)) ≤ (m:ℝ)/Real.sqrt (g:ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hB hsg.le
    have ht₂ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) B)
    rw [show (B:ℝ)*((H:ℝ)/g+1)*Real.sqrt (g:ℝ) =
      (B:ℝ)*((H:ℝ)/g*Real.sqrt (g:ℝ))+(B:ℝ)*Real.sqrt (g:ℝ) by ring,hs']
    linarith only [ht₁,ht₂,hBg,hratio]
  have hBn : B ≤ m := Nat.div_le_self _ _
  have hharm : harmonicReal B ≤ 9*t := by
    by_cases he : B = 0
    · simp only [he,harmonicReal,Finset.range_zero,Finset.sum_empty]; positivity
    · have hBp : 0 < (B:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      have hh := harmonic_le_log_succ (B-1)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr he)] at hh
      have hlog : Real.log (B:ℝ) ≤ Real.log (m:ℝ) := (Real.log_le_log_iff hBp hmp).2 (by exact_mod_cast hBn)
      have hp := log_le_eighth_power (m:ℝ) hm'
      change 1+Real.log (m:ℝ) ≤ 9*t at hp
      linarith only [hh,hlog,hp]
  have hcoll : 2*(H:ℝ)^2*harmonicReal B ≤ 72*M := by
    have hu := mul_le_mul_of_nonneg_left hharm (show 0 ≤ 2*(H:ℝ)^2 by positivity)
    have hs : (H:ℝ)^2 ≤ (2*x)^2 := pow_le_pow_left₀ hHp.le hH' _
    have ht' := mul_le_mul_of_nonneg_right hs ht.le
    have he : x^2*t = M := by
      dsimp [x,t,M]
      rw [pow_two,← Real.rpow_add hmp,← Real.rpow_add hmp]
      norm_num
    nlinarith only [hu,ht',he]
  have hLS : (m:ℝ)^(2/3:ℝ) ≤ M := Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)
  have hHle : (H:ℝ) ≤ 2*M := hH'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num : (3/8:ℝ) ≤ 7/8)) (by positivity))
  have hB' : (B:ℝ) ≤ 2*M := ((le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) B) hg1)).trans hBg
  have hd : drift ≤ K*M := by
    rw [Real.sqrt_eq_rpow] at hdrift
    exact hdrift.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm' (by norm_num)) hK)
  change 20*(1+(m:ℝ)^(2/3:ℝ))+(B:ℝ)*(2*g+25*((H:ℝ)/g+1)*Real.sqrt (g:ℝ))+
    2*(H:ℝ)^2*harmonicReal B+drift+(H:ℝ)+4*((B:ℝ)+1)+4 ≤ (200+K)*(1+M)
  nlinarith only [hLS,hBg,hBhalf,hcoll,hHle,hB',hd,hK,hM]

end
end BFAsymptotic.WarmSampling
