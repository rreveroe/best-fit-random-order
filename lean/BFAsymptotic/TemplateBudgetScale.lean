import BFAsymptotic.TemplateRounding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BFAsymptotic

noncomputable section

def blockGroupCount (h : ℕ) : ℕ := ⌈(h:ℝ)^(1/3:ℝ)⌉₊
def templateDrawCount (h N b' : ℕ) : ℕ := ⌈(h:ℝ)*b'/N⌉₊

theorem block_group_pos {h : ℕ} (hh : 0 < h) : 0 < blockGroupCount h :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hh) _)

theorem draw_count_le {h N d' : ℕ} (hd : d' ≤ N) : templateDrawCount h N d' ≤ h := by
  unfold templateDrawCount
  apply Nat.ceil_le.mpr
  by_cases he : N = 0
  · simp [he]
  · have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
    apply (div_le_iff₀ hn).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (by positivity)

theorem draw_mean_ge_share (h N d' : ℕ) : (h:ℝ)*d'/N ≤ templateDrawCount h N d' := Nat.le_ceil _

/-- U2 arithmetic: the box budget increase and the two class deviations
are bounded on the cube-root grid with a fixed absolute constant. -/
theorem template_budget_scale (N h D d' : ℕ) (hN : 0 < N) (hh : 0 < h)
    (hD : d' ≤ D+2*(rankWidth N (blockGroupCount h)-1)) (hd' : d' ≤ N) :
    let g := blockGroupCount h
    let b := templateDrawCount h N d'
    (b:ℝ)-(h:ℝ)*D/N + Real.sqrt (2*(g:ℝ))*(Real.sqrt (h:ℝ)+Real.sqrt (9*(b:ℝ))) ≤
      12*(1+(h:ℝ)^(2/3:ℝ)) := by
  dsimp only
  let g := blockGroupCount h
  let b := templateDrawCount h N d'
  let x := (h:ℝ)^(1/3:ℝ)
  let y := (h:ℝ)^(2/3:ℝ)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hh1 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have hx : 1 ≤ x := Real.one_le_rpow hh1 (by norm_num)
  have hy : 0 ≤ y := Real.rpow_nonneg hh'.le _
  have hg : x ≤ (g:ℝ) := Nat.le_ceil _
  have hg' : (g:ℝ) ≤ 2*x := (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans (by linarith only [hx])
  have hg0 : 0 < (g:ℝ) := by linarith only [hx,hg]
  have hxy : x*y = h := by dsimp [x,y]; rw [← Real.rpow_add hh']; norm_num
  have hratio : (h:ℝ)/g ≤ y := by
    apply (div_le_iff₀ hg0).mpr
    rw [← hxy,mul_comm x y]
    exact mul_le_mul_of_nonneg_left hg hy
  have hq : ((rankWidth N g-1:ℕ):ℝ) ≤ (N:ℝ)/g := by
    apply (le_div_iff₀ hg0).mpr
    have h := (Nat.div_mul_le_self (N-1) g).trans (Nat.sub_le _ _)
    simpa only [rankWidth,Nat.add_sub_cancel] using (show ((((N-1)/g:ℕ):ℝ)*(g:ℝ) ≤ (N:ℝ)) by exact_mod_cast h)
  have hD' : (d':ℝ) ≤ (D:ℝ)+2*((rankWidth N g-1:ℕ):ℝ) := by exact_mod_cast hD
  have hb : (b:ℝ) ≤ (h:ℝ)*d'/N+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hdiff : (b:ℝ)-(h:ℝ)*D/N ≤ 1+2*y := by
    have hu := mul_le_mul_of_nonneg_left (show (d':ℝ) ≤ D+2*((N:ℝ)/g) from by
      linarith only [hD',hq]) (show 0 ≤ (h:ℝ)/N by positivity)
    have hb' : (h:ℝ)*d'/N = ((h:ℝ)/N)*d' := by ring
    have he : ((h:ℝ)/N)*((D:ℝ)+2*((N:ℝ)/g)) = (h:ℝ)*D/N+2*((h:ℝ)/g) := by
      field_simp [hN'.ne',hg0.ne']
    rw [← hb',he] at hu
    linarith only [hu,hb,hratio]
  have hb' : (b:ℝ) ≤ h := by exact_mod_cast draw_count_le (h := h) hd'
  have h9 : Real.sqrt (9*(b:ℝ)) ≤ 3*Real.sqrt (h:ℝ) := by
    calc
      _ ≤ Real.sqrt (9*(h:ℝ)) := Real.sqrt_le_sqrt (by linarith only [hb'])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9),show Real.sqrt (9:ℝ) = 3 by
          rw [show (9:ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  have hroot : Real.sqrt (2*(g:ℝ))*Real.sqrt (h:ℝ) ≤ 2*y := by
    have hle : 2*(g:ℝ) ≤ 4*x := by linarith only [hg']
    calc
      _ ≤ Real.sqrt (4*x)*Real.sqrt (h:ℝ) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
      _ = 2*y := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt (4:ℝ) = 2 by
          rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
        rw [mul_assoc,← Real.sqrt_mul (by linarith : 0 ≤ x)]
        have he : x*(h:ℝ) = y^2 := by
          dsimp [x,y]
          conv_lhs => arg 2; rw [← Real.rpow_one (h:ℝ)]
          rw [← Real.rpow_add hh',pow_two,← Real.rpow_add hh']
          norm_num
        rw [he,Real.sqrt_sq hy]
  have hprod := mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg (2*(g:ℝ)))
  change (b:ℝ)-(h:ℝ)*D/N + Real.sqrt (2*(g:ℝ))*(Real.sqrt (h:ℝ)+Real.sqrt (9*(b:ℝ))) ≤ 12*(1+y)
  nlinarith only [hroot,hprod,hdiff,hy]

end
end BFAsymptotic
