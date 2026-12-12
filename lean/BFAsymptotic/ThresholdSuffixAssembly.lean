import BFAsymptotic.ThresholdBlockSuffixMean

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

set_option maxHeartbeats 1100000 in
/-- U4-S assembly of the finite maximal estimate and U2. The specified
prefix means are for the actual deterministic blocks. In particular the
proof never takes a conditional expectation at `cut`. -/
theorem sampled_suffix_budget (J : Instance) {K : Type*} [Fintype K] [DecidableEq K]
    (n h : ℕ) (hp : 0 < h) (R : ℕ → Finset (Label J)) (hR : ∀ i < n, (R i).card = h)
    (key : ℕ → Order J → K) (reward err : ℕ → Order J → ℝ) (b : ℝ)
    (keyPast : ∀ ⦃i j ω ω'⦄, i ≤ j → key j ω = key j ω' → key i ω = key i ω')
    (cut : Order J → ℕ) (hc : ∀ ω, cut ω ≤ n) :
    let budget (i : ℕ) (π : Order J) := (13/10:ℝ)*restrictedCost J ((R i).map π.toEmbedding)
    (∀ ⦃i ω ω'⦄, key (i+1) ω = key (i+1) ω' → reward i ω-budget i ω = reward i ω'-budget i ω') →
    (∀ i < n, ∀ ω, |reward i ω-budget i ω| ≤ b) →
    (∀ i < n, ∀ ω, fiberMean (key i) (fun x => reward i x-budget i x) (key i ω) ≤ err i ω) →
    (∀ ω i, i < n → 0 ≤ err i ω) →
    let share := (h:ℝ)*restrictedCost J Finset.univ/J.n
    permMean J (fun π => suffixSum reward n (cut π) π) ≤
      permMean J (fun π => (13/10:ℝ)*((n-cut π:ℕ):ℝ)*share)+
      (13/10:ℝ)*(n:ℝ)*12*(1+(h:ℝ)^(2/3:ℝ))+
      (∑ i ∈ Finset.range n, permMean J (err i))+6*Real.sqrt (1+4*(n:ℝ)*b^2) := by
  dsimp only
  intro known bounded bias errNonneg
  let budget (i : ℕ) (π : Order J) := (13/10:ℝ)*restrictedCost J ((R i).map π.toEmbedding)
  let share := (h:ℝ)*restrictedCost J Finset.univ/J.n
  let R' (i : Fin n) := R i.val
  let selected (π : Order J) := (Finset.univ : Finset (Fin n)).filter (fun i => cut π ≤ i.val)
  let ex (π : Order J) := ∑ i ∈ selected π, blockOverspend J h ((R' i).map π.toEmbedding)
  have hu := selected_blocks_budget_excess J R' h hp (fun i => hR i.val i.isLt) selected
  simp only [Fintype.card_fin] at hu
  have h₁ := fixed_history_suffix_budget n key reward budget err b keyPast known bounded bias errNonneg cut hc
  simp only [uniform_average_mean] at h₁
  have heq (f : Order J → ℝ) : mean f = permMean J f := rfl
  simp only [heq] at h₁
  have hb' (π : Order J) : suffixSum budget n (cut π) π ≤ (13/10:ℝ)*((n-cut π:ℕ):ℝ)*share+(13/10:ℝ)*ex π := by
    let T := (Finset.range n).filter (fun i => cut π ≤ i)
    have hCard : T.card = n-cut π := by
      have he : T = Finset.range n \ Finset.range (cut π) := by ext j; simp [T,not_lt]
      rw [he,Finset.card_sdiff_of_subset (Finset.range_mono (hc π)),Finset.card_range,Finset.card_range]
    have hs : (∑ i ∈ T, blockOverspend J h ((R i).map π.toEmbedding)) = ex π := by
      simp only [ex,selected,R',Finset.sum_filter,T]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if cut π ≤ i then blockOverspend J h ((R i).map π.toEmbedding) else 0)]
    have hb₀ (i : ℕ) : budget i π ≤ (13/10:ℝ)*share+(13/10:ℝ)*blockOverspend J h ((R i).map π.toEmbedding) := by
      have hu := le_max_right 0 ((restrictedCost J ((R i).map π.toEmbedding):ℝ)-share)
      change (13/10:ℝ)*restrictedCost J ((R i).map π.toEmbedding) ≤ (13/10:ℝ)*share+(13/10:ℝ)*
        max 0 ((restrictedCost J ((R i).map π.toEmbedding):ℝ)-share)
      linarith only [hu]
    have hh := Finset.sum_le_sum (s := T) (fun i _ => hb₀ i)
    rw [Finset.sum_add_distrib] at hh
    change suffixSum budget n (cut π) π ≤ (∑ i ∈ T, (13/10:ℝ)*share) +
      (∑ i ∈ T, (13/10:ℝ)*blockOverspend J h ((R i).map π.toEmbedding)) at hh
    have he₂ : (∑ i ∈ T, (13/10:ℝ)*blockOverspend J h ((R i).map π.toEmbedding)) = (13/10:ℝ)*ex π := by
      calc
        _ = (13/10:ℝ)*(∑ i ∈ T, blockOverspend J h ((R i).map π.toEmbedding)) := (Finset.mul_sum ..).symm
        _ = _ := congrArg (fun x : ℝ => (13/10:ℝ)*x) hs
    rw [he₂,Finset.sum_const,nsmul_eq_mul,hCard] at hh
    linarith only [hh]
  have hb₂ := permMean_mono J hb'
  change _ ≤ mean _ at hb₂
  simp only [mean,Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc] at hb₂
  change permMean J (fun π => suffixSum budget n (cut π) π) ≤
    permMean J (fun π => (13/10:ℝ)*((n-cut π:ℕ):ℝ)*share)+(13/10:ℝ)*permMean J ex at hb₂
  change permMean J ex ≤ _ at hu
  linarith only [h₁,hb₂,hu]

end
end BFAsymptotic
