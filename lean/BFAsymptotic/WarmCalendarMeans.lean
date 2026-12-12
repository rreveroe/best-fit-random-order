import BFAsymptotic.WarmCalendarStepMean

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section

variable {A : Type*} {m u : ℕ}

/-- Only complete fixed-width blocks are indexed. The remaining suffix
with fewer than H regular letters will be debited separately. -/
def calendarStart (P : CausalPolicy A m u) (H : ℕ) (j : Fin (m/H)) : ℕ := P.regularCut (j.val*H)
def calendarStop (P : CausalPolicy A m u) (H : ℕ) (j : Fin (m/H)) : ℕ := P.regularCut ((j.val+1)*H)

theorem full_calendar_separated (P : CausalPolicy A m u) (H : ℕ) (i j : Fin (m/H)) (h : i ≠ j) :
    calendarStop P H i ≤ calendarStart P H j ∨ calendarStop P H j ≤ calendarStart P H i := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl (P.regularCut_mono (Nat.mul_le_mul_right H (Nat.succ_le_of_lt h)))
  · exact Or.inr (P.regularCut_mono (Nat.mul_le_mul_right H (Nat.succ_le_of_lt h)))

private theorem mean_fin_sum {X Y : Type*} [Fintype X] [Fintype Y] (F : Y → X → ℝ) :
    mean (fun x => ∑ y, F y x) = ∑ y, mean (F y) := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem sum_full_blocks {m H : ℕ} (hH : 0 < H) :
    (∑ j : Fin (m/H), (H:ℝ)^3/((m:ℝ)-j.val*H)) ≤ (H:ℝ)^2*harmonicReal (m/H) := by
  have h := calendar_collision_sum m H (m/H) hH (by simpa [Nat.mul_comm] using Nat.div_mul_le_self m H)
  have he : harmonicReal (m/H) = ∑ j : Fin (m/H), 1/((j.val:ℝ)+1) := by
    unfold harmonicReal
    exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => 1/((j:ℝ)+1)) (m/H)).symm
  rwa [he]

theorem full_calendar_mean (P : CausalPolicy (Fin m) m u) (H g : ℕ) (hH : 0 < H) (hg : 0 < g)
    (initial : State) (size : Fin m → ℝ) (reserved : Finset (Fin m))
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let I (π : Equiv.Perm (Fin m)) := P.run initial size π
    let c (π : Equiv.Perm (Fin m)) := ∑ j : Fin (m/H), ((blockCompletions (I π) (calendarStart P H j) (calendarStop P H j)).card:ℝ)
    let Z (π : Equiv.Perm (Fin m)) := ∑ j : Fin (m/H), (virtualBlockScore (I π) (calendarStart P H j) (calendarStop P H j) reserved:ℝ)
    residualBlockKappa size (id : Fin m → Fin m) reserved*mean c ≤
      mean Z + (m/H:ℕ)*(2*(g:ℝ)+25*(H/g:ℕ)*Real.sqrt (g:ℝ)) +
      2*(H:ℝ)^2*harmonicReal (m/H) + 72*Real.sqrt (m:ℝ) := by
  dsimp only
  let κ := residualBlockKappa size (id : Fin m → Fin m) reserved
  let I (π : Equiv.Perm (Fin m)) := P.run initial size π
  let C (j : Fin (m/H)) (π : Equiv.Perm (Fin m)) := ((blockCompletions (I π) (calendarStart P H j) (calendarStop P H j)).card:ℝ)
  let Z (j : Fin (m/H)) (π : Equiv.Perm (Fin m)) := (virtualBlockScore (I π) (calendarStart P H j) (calendarStop P H j) reserved:ℝ)
  let e := 2*(g:ℝ)+25*(H/g:ℕ)*Real.sqrt (g:ℝ)
  have hb (j : Fin (m/H)) : j.val*H+H ≤ m := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right H (Nat.succ_le_of_lt j.isLt)).trans (Nat.div_mul_le_self _ _)
  have hcond (j : Fin (m/H)) : κ*mean (C j) ≤ mean (Z j)+e+
      2*(H:ℝ)^3/(m-j.val*H:ℝ)+36*((H:ℝ)/Real.sqrt (m-j.val*H:ℝ)) := by
    have h := calendar_step_global P (j.val*H) (hb j) hH initial size reserved g hg hI hA
    have he : ((m:ℝ)-(j.val*H:ℕ)) = (m-j.val*H:ℝ) := by push_cast; rfl
    rw [he] at h
    have hidx : j.val*H+H = (j.val+1)*H := by rw [Nat.add_mul,one_mul]
    simpa only [C,Z,I,κ,e,calendarStart,calendarStop,CausalPolicy.regularWindow,hidx,add_assoc] using h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcond j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hc := sum_full_blocks (m := m) (H := H) hH
  have hd := residual_sqrt_calendar m H (m/H) hH (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self m H)
  have h₂ : (∑ j : Fin (m/H), 2*(H:ℝ)^3/(m-j.val*H:ℝ)) ≤ 2*(H:ℝ)^2*harmonicReal (m/H) := by
    simp only [mul_div_assoc,← Finset.mul_sum]
    nlinarith only [hc]
  have h₃ : 36*(∑ j : Fin (m/H), (H:ℝ)/Real.sqrt (m-j.val*H:ℝ)) ≤ 72*Real.sqrt (m:ℝ) := by linarith only [hd]
  change κ*mean (fun π => ∑ j, C j π) ≤ mean (fun π => ∑ j, Z j π)+ (m/H:ℕ)*e+
    2*(H:ℝ)^2*harmonicReal (m/H)+72*Real.sqrt (m:ℝ)
  rw [mean_fin_sum C,mean_fin_sum Z]
  linarith only [hs,h₂,h₃]

end
end BFAsymptotic.WarmClock
