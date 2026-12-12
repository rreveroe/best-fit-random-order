import BFAsymptotic.PermutationPrefixBalance
import BFAsymptotic.ThresholdSuffixBudget

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section

private theorem avg_sub {Ω : Type*} [Fintype Ω] (p : CycleLaw Ω) (f g : Ω → ℝ) :
    p.average (fun x => f x-g x) = p.average f-p.average g := by
  simp only [CycleLaw.average,tsum_fintype,mul_sub,Finset.sum_sub_distrib]

theorem permPrefix_step {N j : ℕ} (hj : j < N) (a : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    permPrefix a (j+1) π = permPrefix a j π + a (π ⟨j,hj⟩) := by
  let k : Fin N := ⟨j,hj⟩
  have h (i : Fin N) : (if i.val < j+1 then a (π i) else 0) =
      (if i.val < j then a (π i) else 0)+(if i=k then a (π i) else 0) := by
    by_cases he : i=k
    · subst i; simp [k]
    · have he' : i.val ≠ j := fun hh => he (Fin.ext hh)
      have heq : i.val < j+1 ↔ i.val < j := by omega
      simp only [heq,if_neg he,add_zero]
  unfold permPrefix
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,k]

def bridgeForecast {N : ℕ} (a : Fin N → ℝ) (j : ℕ) (π : Equiv.Perm (Fin N)) : ℝ :=
  -permPrefix a j π/((N:ℝ)-j)

def scaledBridge {N : ℕ} (a : Fin N → ℝ) (j : ℕ) (π : Equiv.Perm (Fin N)) : ℝ :=
  (N:ℝ)*permPrefix a j π/((N:ℝ)-j)

def bridgeIncrement {N : ℕ} (a : Fin N → ℝ) (j : ℕ) (π : Equiv.Perm (Fin N)) : ℝ :=
  scaledBridge a (j+1) π - scaledBridge a j π

theorem partial_is_bridge {N : ℕ} (a : Fin N → ℝ) (j : ℕ) (π : Equiv.Perm (Fin N)) :
    martPartial (bridgeIncrement a) j π = scaledBridge a j π := by
  induction j with
  | zero => simp [martPartial,scaledBridge,permPrefix]
  | succ j ih =>
    rw [martPartial,Finset.sum_range_succ,← martPartial,ih,bridgeIncrement]
    ring

private theorem bridge_measurable {N j k : ℕ} (a : Fin N → ℝ) (h : k ≤ j) :
    PrefixMeasurable j (scaledBridge a k) := by
  intro π σ hp
  have he := permPrefix_measurable a k π σ (fun i hi => hp i (hi.trans_le h))
  simp only [scaledBridge,he]

private theorem incr_formula {N j : ℕ} (hj : j+1 < N) (a : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    bridgeIncrement a j π = ((N:ℝ)/((N:ℝ)-(j+1:ℕ)))*(a (π ⟨j,by omega⟩)-bridgeForecast a j π) := by
  have h₁ : (j:ℝ) < (N:ℝ) := by exact_mod_cast (show j < N by omega)
  have h₂ : ((j+1:ℕ):ℝ) < (N:ℝ) := by exact_mod_cast hj
  unfold bridgeIncrement scaledBridge bridgeForecast
  rw [permPrefix_step (show j < N by omega) a π]
  rw [Nat.cast_succ] at h₂ ⊢
  field_simp [(sub_pos.mpr h₁).ne',(sub_pos.mpr h₂).ne']
  ring

/-- The next centered bridge increment is orthogonal to each function
of the revealed labels, including a first-crossing stopped value. -/
theorem bridge_predictable_cross {N j : ℕ} (hj : j+1 < N) (a : Fin N → ℝ) (ha : ∑ i, a i = 0)
    (F : Equiv.Perm (Fin N) → ℝ) (hF : PrefixMeasurable j F) :
    (permLaw N).average (fun π => F π*bridgeIncrement a j π) = 0 := by
  let p := permLaw N
  have he := perm_predictable_next (show j < N by omega) a F hF
  rw [ha] at he
  simp only [zero_sub,mul_div_assoc] at he
  have h (π : Equiv.Perm (Fin N)) : F π*bridgeIncrement a j π = ((N:ℝ)/((N:ℝ)-(j+1:ℕ)))*
      (F π*a (π ⟨j,by omega⟩)-F π*bridgeForecast a j π) := by rw [incr_formula hj]; ring
  simp only [h,finite_avg_scale,avg_sub,bridgeForecast,he,sub_self,mul_zero]

private theorem stopped_bridge_predictable {N j : ℕ} (a : Fin N → ℝ) (b : ℝ) :
    PrefixMeasurable j (fun π => if notHit (bridgeIncrement a) b j π then stoppedPartial (bridgeIncrement a) b j π else 0) := by
  intro π σ hp
  have hP (k : ℕ) (hk : k ≤ j) : martPartial (bridgeIncrement a) k π = martPartial (bridgeIncrement a) k σ := by
    rw [partial_is_bridge,partial_is_bridge]
    exact bridge_measurable a hk π σ hp
  have hH (k : ℕ) (hk : k ≤ j) : notHit (bridgeIncrement a) b k π ↔ notHit (bridgeIncrement a) b k σ := by
    unfold notHit
    constructor <;> intro h l hl
    · rw [← hP l (hl.trans hk)]; exact h l hl
    · rw [hP l (hl.trans hk)]; exact h l hl
  have hS : stoppedPartial (bridgeIncrement a) b j π = stoppedPartial (bridgeIncrement a) b j σ := by
    unfold stoppedPartial
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hD : bridgeIncrement a k π = bridgeIncrement a k σ := by
      unfold bridgeIncrement
      rw [bridge_measurable a (Nat.succ_le_of_lt hk') π σ hp,bridge_measurable a hk'.le π σ hp]
    by_cases he : notHit (bridgeIncrement a) b k π
    · rw [if_pos he,if_pos ((hH _ hk'.le).mp he),hD]
    · rw [if_neg he,if_neg (fun h => he ((hH _ hk'.le).mpr h))]
  dsimp only
  by_cases he : notHit (bridgeIncrement a) b j π
  · rw [if_pos he,if_pos ((hH _ le_rfl).mp he),hS]
  · rw [if_neg he,if_neg (fun h => he ((hH _ le_rfl).mpr h))]

private theorem perm_coordinate_avg {N : ℕ} (f : Fin N → ℝ) (i : Fin N) :
    (permLaw N).average (fun π => f (π i)) = (∑ j, f j)/(N:ℝ) := by
  have h0 : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hh := perm_predictable_next (j := 0) h0 f (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul,permPrefix,Nat.not_lt_zero,if_false,Finset.sum_const_zero,sub_zero,
    Nat.cast_zero,CycleLaw.average_const] at hh
  have he := average_swap_positions (fun π => f (π ⟨0,h0⟩)) ⟨0,h0⟩ i
  simp only [Equiv.trans_apply,Equiv.swap_apply_left] at he
  exact he.trans hh

/-- Uniform second-moment bound for each step of the front-half bridge. -/
private theorem bridge_increment_square {N j : ℕ} (hj : j+1 ≤ N/2) (a : Fin N → ℝ) (ha : ∑ i, a i = 0) :
    (permLaw N).average (fun π => (bridgeIncrement a j π)^2) ≤ 4*((∑ i, (a i)^2)/(N:ℝ)) := by
  let p := permLaw N
  have hk : j+1 < N := by omega
  let i : Fin N := ⟨j,by omega⟩
  let F := bridgeForecast a j
  let X (π : Equiv.Perm (Fin N)) := a (π i)
  have hm : PrefixMeasurable j F := by
    intro π σ h
    simp only [F,bridgeForecast,permPrefix_measurable a j π σ h]
  have he := perm_predictable_next i.isLt a F hm
  rw [ha] at he
  simp only [zero_sub,mul_div_assoc] at he
  have he' : p.average (fun π => F π*X π) = p.average (fun π => (F π)^2) := by
    change p.average (fun π => F π*X π) = _
    rw [he]
    simp only [F,bridgeForecast,pow_two,i,p]
  have hsq : p.average (fun π => (X π-F π)^2) ≤ p.average (fun π => (X π)^2) := by
    have hw (π : Equiv.Perm (Fin N)) : (X π-F π)^2 = X π^2+F π^2-2*(F π*X π) := by ring
    have hn : 0 ≤ p.average (fun π => (F π)^2) := by
      simpa only [CycleLaw.average_const] using finite_avg_mono p (f := fun _ => 0) (fun π => sq_nonneg (F π))
    simp only [hw,avg_sub,finite_avg_add,finite_avg_scale,he']
    linarith only [hn]
  let L := ((N:ℝ)/((N:ℝ)-(j+1:ℕ)))
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 ≤ L ∧ L ≤ 2 := by
    have hd : 0 < (N:ℝ)-(j+1:ℕ) := sub_pos.mpr (by exact_mod_cast hk)
    have h2 : 2*(((j+1:ℕ):ℝ)) ≤ N := by exact_mod_cast (show 2*(j+1) ≤ N by omega)
    refine ⟨div_nonneg hN.le hd.le,(div_le_iff₀ hd).2 (by linarith only [h2])⟩
  have hc := perm_coordinate_avg (fun i => (a i)^2) i
  have hv : 0 ≤ (∑ i, (a i)^2)/(N:ℝ) := div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))) hN.le
  have hs := mul_le_mul_of_nonneg_left hsq (sq_nonneg L)
  change p.average (fun π => (X π)^2) = _ at hc
  rw [hc] at hs
  have hL : L^2 ≤ 4 := by nlinarith only [mul_le_mul_of_nonneg_left hl.2 hl.1,hl.2]
  have hb (π : Equiv.Perm (Fin N)) : (bridgeIncrement a j π)^2 = L^2*(X π-F π)^2 := by
    rw [incr_formula hk,mul_pow]
  change p.average (fun π => (bridgeIncrement a j π)^2) ≤ _
  rw [show (fun π => (bridgeIncrement a j π)^2) = _ from funext hb,finite_avg_scale]
  exact hs.trans (mul_le_mul_of_nonneg_right hL hv)

/-- Front half maximal bridge: no dependence on the number of different
scores. Centered scores may be real and of either sign. -/
theorem perm_front_bridge_max {N : ℕ} (a : Fin N → ℝ) (ha : ∑ i, a i = 0) :
    (permLaw N).average (martMax (bridgeIncrement a) (N/2)) ≤ 3*Real.sqrt (1+2*∑ i, (a i)^2) := by
  have h := mart_max_mean (permLaw N) (bridgeIncrement a) (N/2) (fun b j hj => by
    have hk : j+1 < N := by omega
    have hc := bridge_predictable_cross hk a ha _ (stopped_bridge_predictable (j := j) a b)
    have he : (fun π : Equiv.Perm (Fin N) => if notHit (bridgeIncrement a) b j π then stoppedPartial (bridgeIncrement a) b j π * bridgeIncrement a j π else 0) =
        fun π => (if notHit (bridgeIncrement a) b j π then stoppedPartial (bridgeIncrement a) b j π else 0)*bridgeIncrement a j π := by
      funext π
      split <;> simp_all
    rwa [he])
  have hs : (∑ j ∈ Finset.range (N/2), (permLaw N).average (fun π => (bridgeIncrement a j π)^2)) ≤ 2*∑ i, (a i)^2 := by
    by_cases hN : N=0
    · subst N; simp
    · have hp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      have hsum := Finset.sum_le_sum (s := Finset.range (N/2)) (fun j hj => bridge_increment_square (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) a ha)
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
      have hhalf : ((N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
        exact_mod_cast Nat.div_mul_le_self N 2
      have hv : 0 ≤ 4*((∑ i, (a i)^2)/(N:ℝ)) :=
        mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))) hp.le)
      have he := mul_le_mul_of_nonneg_right hhalf hv
      have he' : (N:ℝ)/2*(4*((∑ i, (a i)^2)/(N:ℝ))) = 2*∑ i, (a i)^2 := by field_simp [hp.ne']; ring
      rw [he'] at he
      exact hsum.trans he
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_left hs 1)) (by norm_num))

end
end BFAsymptotic
