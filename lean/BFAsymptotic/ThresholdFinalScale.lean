import BFAsymptotic.ThresholdComplementMean
import BFAsymptotic.LimitAssembly

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

def finalWidth (N : ℕ) : ℕ := ⌈(N:ℝ)^(4/5:ℝ)⌉₊
def finalMesh (N : ℕ) : ℝ := ((finalWidth N:ℕ):ℝ)^(-(1/8:ℝ))

set_option maxHeartbeats 1500000 in
/-- The calendar parameters yield the uniform nine-tenths error. The
calculation sees only N, never the length of the physical filler word. -/
theorem final_scale (N : ℕ) (hN : 0 < N) :
    cutError N (finalWidth N) (finalMesh N)+peakPrice (finalMesh N)*18*Real.sqrt (N:ℝ) ≤ 2000*(N:ℝ)^(9/10:ℝ) := by
  let x := (N:ℝ)^(1/10:ℝ)
  let y := (N:ℝ)^(4/5:ℝ)
  let m := (N:ℝ)^(9/10:ℝ)
  let h := finalWidth N
  let q := N/h
  let r := (h:ℝ)^(1/8:ℝ)
  let δ := finalMesh N
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := zero_lt_one.trans_le hn
  have hx : 1 ≤ x := Real.one_le_rpow hn (by norm_num)
  have hy : 1 ≤ y := Real.one_le_rpow hn (by norm_num)
  have hm : 1 ≤ m := Real.one_le_rpow hn (by norm_num)
  have hxm : x ≤ m := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hym : y ≤ m := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hh : y ≤ (h:ℝ) := Nat.le_ceil _
  have hh' : (h:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one (by linarith : 0 ≤ y)).le.trans (by linarith only [hy])
  have hh1 : 1 ≤ (h:ℝ) := hy.trans hh
  have hhp : 0 < (h:ℝ) := zero_lt_one.trans_le hh1
  have hrp : 0 < r := Real.rpow_pos_of_pos hhp _
  have hxy : x*y=m := by dsimp [x,y,m]; rw [← Real.rpow_add hn']; norm_num
  have hxmN : x*m=N := by dsimp [x,m]; rw [← Real.rpow_add hn']; norm_num
  have hr : x ≤ r := by
    have he : y^(1/8:ℝ)=x := by dsimp [y,x]; rw [← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ))]; norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by linarith) hh (by norm_num)
  have hr' : r ≤ 2*x := by
    have h2 : (2:ℝ)^(1/8:ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc
      _ ≤ (2*y)^(1/8:ℝ) := Real.rpow_le_rpow (by positivity) hh' (by norm_num)
      _ = (2:ℝ)^(1/8:ℝ)*x := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by linarith)]
        dsimp [y,x]; rw [← Real.rpow_mul (by positivity : 0 ≤ (N:ℝ))]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by linarith)
  have hδ : δ = 1/r := by
    dsimp [δ,finalMesh,r]
    rw [Real.rpow_neg hhp.le]
    ring
  have hδinv : 1/δ=r := by rw [hδ,one_div,one_div,inv_inv]
  have hq : (q:ℝ)*(h:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N h
  have hpow : (h:ℝ)^(7/8:ℝ)*r = h := by dsimp [r]; rw [← Real.rpow_add hhp]; norm_num
  have hterm : (q:ℝ)*(h:ℝ)^(7/8:ℝ) ≤ m := by
    apply (mul_le_mul_iff_of_pos_right hrp).mp
    rw [mul_assoc,hpow]
    exact hq.trans (by rw [← hxmN,mul_comm x m]; exact mul_le_mul_of_nonneg_left hr (by linarith))
  have hmesh : (q:ℝ)*(h:ℝ)*δ ≤ m := by
    rw [hδ,← mul_div_assoc,mul_one]
    apply (div_le_iff₀ hrp).2
    exact hq.trans (by rw [← hxmN,mul_comm x m]; exact mul_le_mul_of_nonneg_left hr (by linarith))
  have hgrid : (q:ℝ)*(1+(h:ℝ)^(2/3:ℝ)) ≤ 2*m := by
    have he := Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (2/3:ℝ) ≤ 7/8)
    have hp : 1 ≤ (h:ℝ)^(7/8:ℝ) := Real.one_le_rpow hh1 (by norm_num)
    have hu := mul_le_mul_of_nonneg_left (show 1+(h:ℝ)^(2/3:ℝ) ≤ 2*(h:ℝ)^(7/8:ℝ) by linarith only [he,hp]) (Nat.cast_nonneg (α:=ℝ) q)
    nlinarith only [hu,hterm]
  have htrial : (q:ℝ)*(272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*δ) ≤ 546*m := by
    have hp := mul_le_mul_of_nonneg_left (Real.one_le_rpow hh1 (by norm_num : (0:ℝ) ≤ 7/8)) (Nat.cast_nonneg (α:=ℝ) q)
    nlinarith only [hterm,hmesh,hp]
  have hsqrt : Real.sqrt (N:ℝ) ≤ m := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hxsqrt : x*Real.sqrt (N:ℝ) ≤ m := by
    dsimp [x,m]
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn']
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hss : Real.sqrt (1+4*(q:ℝ)*(2*(h:ℝ))^2) ≤ 6*m := by
    have hq' := mul_le_mul_of_nonneg_right hq hhp.le
    have hh'' := mul_le_mul_of_nonneg_left hh' hn'.le
    have he : (N:ℝ)*y = m^2 := by
      dsimp [y,m]
      conv_lhs => arg 1; rw [← Real.rpow_one (N:ℝ)]
      rw [pow_two,← Real.rpow_add hn',← Real.rpow_add hn']
      norm_num
    have hms : 1 ≤ m^2 := by nlinarith only [hm,mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith,?_⟩
    nlinarith only [hq',hh'',he,hms]
  have hprefix : (1+1/δ)*(9*(h:ℝ)+3) ≤ 63*m := by
    have hr0 : 1+1/δ ≤ 3*x := by rw [hδinv]; linarith only [hx,hr']
    have hQ : 9*(h:ℝ)+3 ≤ 21*y := by linarith only [hh',hy]
    have H := mul_le_mul hr0 hQ (show 0 ≤ 9*(h:ℝ)+3 by positivity) (show 0 ≤ 3*x by linarith)
    nlinarith only [H,hxy]
  have hpeak : peakPrice δ*18*Real.sqrt (N:ℝ) ≤ 1044*m := by
    have he : peakPrice δ ≤ 58*x := by unfold peakPrice; rw [hδinv]; linarith only [hr',hx]
    have H := mul_le_mul_of_nonneg_right he (show 0 ≤ 18*Real.sqrt (N:ℝ) by positivity)
    rw [show peakPrice δ*(18*Real.sqrt (N:ℝ)) = peakPrice δ*18*Real.sqrt (N:ℝ) by ring] at H
    nlinarith only [H,hxsqrt]
  change (13/10:ℝ)*(q:ℝ)*12*(1+(h:ℝ)^(2/3:ℝ))+(q:ℝ)*(272*(1+(h:ℝ)^(7/8:ℝ))+2*(h:ℝ)*δ)+
    72*Real.sqrt (N:ℝ)+6*Real.sqrt (1+4*(q:ℝ)*(2*(h:ℝ))^2)+(1+1/δ)*(9*(h:ℝ)+3)+2+4*(h:ℝ)+
    peakPrice δ*18*Real.sqrt (N:ℝ) ≤ 2000*m
  nlinarith only [hgrid,htrial,hsqrt,hss,hprefix,hpeak,hh',hym,hm]

end
end BFAsymptotic
