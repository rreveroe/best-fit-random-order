import BFAsymptotic.WarmCalendarConditional
import BFAsymptotic.WarmBlockPairMass
import BFAsymptotic.WarmActualCoefficientDrift

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {k r h u : ℕ}

/-- The stock before a deterministic block, obtained without observing
any position of that block. -/
def tailStock (π : Equiv.Perm (Fin (k+r))) : Finset (Fin (k+r)) :=
  (Finset.univ : Finset (Fin r)).map
    ((Function.Embedding.inr.trans finSumFinEquiv.toEmbedding).trans π.toEmbedding)

private theorem tailStock_eq_permuted (π : Equiv.Perm (Fin (k+r))) :
    tailStock (k:=k) (r:=r) π = permutedSet π.symm (Finset.univ.map (Function.Embedding.inr.trans finSumFinEquiv.toEmbedding)) := by
  simp only [tailStock,permutedSet,Finset.map_map,Equiv.symm_symm]

private theorem residualLabels_map (past : Good (k+r) k) (reference : FixedPrefix past) :
    Finset.univ.map (residualLabels past reference) = tailStock reference.val := by
  rfl

private theorem tailStock_same (past : Good (k+r) k) (π σ : FixedPrefix past) :
    tailStock π.val = tailStock σ.val := by
  have hm (v : FixedPrefix past) (x : Fin (k+r)) : x ∈ tailStock v.val ↔ x ∉ Set.range past.val := by
    rw [← residualLabels_map past v]
    constructor
    · rintro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact ((fixed_prefix_residual_equiv past v) i).property
    · intro hx
      obtain ⟨i,hi⟩ := (fixed_prefix_residual_equiv past v).surjective ⟨x,hx⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  ext x
  rw [hm,hm]

private def historyKey (π : Equiv.Perm (Fin (k+r))) : Good (k+r) k := prefixWord (k+r) k (Nat.le_add_right k r) π

private def historyFiber (past : Good (k+r) k) : {π // historyKey π = past} ≃ FixedPrefix past where
  toFun π := ⟨π.val,fun j => congrFun (congrArg Subtype.val π.property) j⟩
  invFun π := ⟨π.val,Subtype.ext (funext π.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 950000 in
/-- A fixed full block averaged over its actual history. The coefficient
is the one for the entire input. Its error remains a mass-weighted
threshold statistic of the residual label set. -/
theorem calendar_step_mean (P : CausalPolicy (Fin (k+r)) (k+r) u) (hr : 0 < r) (hh : h ≤ r)
    (initial : State) (size : Fin (k+r) → ℝ) (reserved : Finset (Fin (k+r))) (g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let D := P.regularWindow k h (Nat.add_le_add_left hh k)
    let c (π : Equiv.Perm (Fin (k+r))) := ((blockCompletions (P.run initial size π) D.start D.stop).card:ℝ)
    let Z (π : Equiv.Perm (Fin (k+r))) := (virtualBlockScore (P.run initial size π) D.start D.stop reserved:ℝ)
    residualBlockKappa size (id : Fin (k+r) → Fin (k+r)) reserved*mean c ≤
      mean Z+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r +
      ((h:ℝ)/2)*mean (fun π => actualResidualDrift (r := r) (tailStock π) size reserved) := by
  dsimp only
  let D := P.regularWindow k h (Nat.add_le_add_left hh k)
  let κ := residualBlockKappa size (id : Fin (k+r) → Fin (k+r)) reserved
  let c (π : Equiv.Perm (Fin (k+r))) := ((blockCompletions (P.run initial size π) D.start D.stop).card:ℝ)
  let Z (π : Equiv.Perm (Fin (k+r))) := (virtualBlockScore (P.run initial size π) D.start D.stop reserved:ℝ)
  let δ (π : Equiv.Perm (Fin (k+r))) := actualResidualDrift (r := r) (tailStock π) size reserved
  let e := 2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r
  have hlinear {X : Type} [Fintype X] (a b d : X → ℝ) :
      mean (fun x => κ*a x-b x-(h:ℝ)/2*d x) = κ*mean a-mean b-(h:ℝ)/2*mean d := by
    unfold mean
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sub_div,sub_div,mul_div_assoc,mul_div_assoc]
  suffices H : mean (fun π => κ*c π-Z π-(h:ℝ)/2*δ π) ≤ e by
    have he := hlinear c Z δ
    change κ*mean c ≤ mean Z+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r+(h:ℝ)/2*mean δ
    dsimp only [e] at H
    linarith only [he,H]
  apply mean_le_of_fiber_mean_le historyKey
  intro past hp
  let f := historyFiber past
  let ref := f (Classical.choice hp)
  let L := residualLabels past ref
  let c' (π : FixedPrefix past) := c π.val
  let Z' (π : FixedPrefix past) := Z π.val
  let δ' (π : FixedPrefix past) := δ π.val
  have eq₁ : mean (fun π : {π // historyKey π = past} => κ*c π.val-Z π.val-(h:ℝ)/2*δ π.val) =
      mean (fun π : FixedPrefix past => κ*c' π-Z' π-(h:ℝ)/2*δ' π) :=
    mean_comp f (fun π => κ*c' π-Z' π-(h:ℝ)/2*δ' π)
  rw [eq₁,hlinear c' Z' δ']
  have eqδ : δ' = fun _ => δ ref.val := funext (fun π => by
    change actualResidualDrift (r := r) (tailStock π.val) size reserved = _
    rw [tailStock_same past π ref])
  have hδ : mean δ' = δ ref.val := by
    rw [eqδ]
    have hc : (Fintype.card (FixedPrefix past):ℝ) ≠ 0 := by
      letI : Nonempty (FixedPrefix past) := ⟨ref⟩
      exact_mod_cast Fintype.card_ne_zero
    simp [mean,nsmul_eq_mul,hc]
  have hW := conditioned_full_block P hr hh initial size reserved past ref g hg hI hA
  change residualBlockKappa size L reserved*mean c' ≤ mean Z'+2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r at hW
  have hk := actual_residual_coefficient_drift (Nat.add_pos_right k hr) hr L size reserved
  change populationFraction (fun i => size (L i) ≤ 1/2)*|residualBlockKappa size L reserved-κ| ≤
    actualResidualDrift (r := r) (Finset.univ.map L) size reserved at hk
  rw [residualLabels_map past ref] at hk
  have hp := D.wor_pairs_le_mass hh initial size ref.val L (P.regularCut_le (k+h)) hI hA
  dsimp only at hp
  have hc := (conditioned_block_score_means P hh initial size reserved past ref).1
  change mean c' = mean (fun π => (D.countWord initial size ref.val L (prefixWord r h hh π).val:ℝ)) at hc
  rw [← hc] at hp
  have hC := coefficient_transfer (populationFraction (fun i => size (L i) ≤ 1/2)) h (mean c')
    (residualBlockKappa size L reserved) κ (δ ref.val) (by positivity) hp hk
  rw [hδ]
  dsimp only [e]
  linarith only [hW,hC]

/-- Single deterministic calendar term after averaging over all actual
histories at regular position k. -/
theorem calendar_step_bound (P : CausalPolicy (Fin (k+r)) (k+r) u) (hr : 0 < r) (hh : h ≤ r)
    (initial : State) (size : Fin (k+r) → ℝ) (reserved : Finset (Fin (k+r))) (g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let D := P.regularWindow k h (Nat.add_le_add_left hh k)
    residualBlockKappa size (id : Fin (k+r) → Fin (k+r)) reserved *
      mean (fun π : Equiv.Perm (Fin (k+r)) => ((blockCompletions (P.run initial size π) D.start D.stop).card:ℝ)) ≤
      mean (fun π : Equiv.Perm (Fin (k+r)) => (virtualBlockScore (P.run initial size π) D.start D.stop reserved:ℝ))+
        2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/r+36*((h:ℝ)/Real.sqrt (r:ℝ)) := by
  dsimp only
  let R : Finset (Fin (k+r)) := (Finset.univ : Finset (Fin r)).map (Function.Embedding.inr.trans finSumFinEquiv.toEmbedding)
  have hR : R.card = r := by simp [R]
  let e : Equiv.Perm (Fin (k+r)) ≃ Equiv.Perm (Fin (k+r)) := ⟨Equiv.symm,Equiv.symm,Equiv.symm_symm,Equiv.symm_symm⟩
  have hδ : mean (fun π : Equiv.Perm (Fin (k+r)) => actualResidualDrift (r := r) (tailStock π) size reserved) ≤ 72/Real.sqrt (r:ℝ) := by
    simp only [tailStock_eq_permuted]
    apply (mean_comp e (fun π => actualResidualDrift (r := r) (permutedSet π R) size reserved)).le.trans
    exact actual_residual_drift_mean (Nat.add_pos_right k hr) hr R hR size reserved
  have hδ' := mul_le_mul_of_nonneg_left hδ (show 0 ≤ (h:ℝ)/2 by positivity)
  have he : (h:ℝ)/2*(72/Real.sqrt (r:ℝ)) = 36*((h:ℝ)/Real.sqrt (r:ℝ)) := by ring
  rw [he] at hδ'
  have hW := calendar_step_mean P hr hh initial size reserved g hg hI hA
  dsimp only at hW
  linarith only [hW,hδ']

/-- A full block expressed in global indices. The residual size is
exactly m-k, not the number of labels of any given size class. -/
theorem calendar_step_global {m : ℕ} (P : CausalPolicy (Fin m) m u) (q : ℕ) (hq : q+h ≤ m)
    (hh : 0 < h) (initial : State) (size : Fin m → ℝ) (reserved : Finset (Fin m)) (g : ℕ) (hg : 0 < g)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let D := P.regularWindow q h hq
    residualBlockKappa size (id : Fin m → Fin m) reserved *
      mean (fun π : Equiv.Perm (Fin m) => ((blockCompletions (P.run initial size π) D.start D.stop).card:ℝ)) ≤
      mean (fun π : Equiv.Perm (Fin m) => (virtualBlockScore (P.run initial size π) D.start D.stop reserved:ℝ))+
        2*(g:ℝ)+25*(h/g:ℕ)*Real.sqrt (g:ℝ)+2*(h:ℝ)^3/((m:ℝ)-q)+36*((h:ℝ)/Real.sqrt ((m:ℝ)-q)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show q ≤ m by omega)
  have hr : 0 < r := by omega
  have hhr : h ≤ r := by omega
  have he : ((q+r:ℕ):ℝ)-q = (r:ℝ) := by push_cast; ring
  rw [he]
  exact calendar_step_bound P hr hhr initial size reserved g hg hI hA

end
end BFAsymptotic.WarmClock
