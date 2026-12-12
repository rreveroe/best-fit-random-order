import BFAsymptotic.FiniteMartingaleMax
import BFAsymptotic.BlockBudgetExcess

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section
variable {Ω : Type*}

theorem martPartial_le_max (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (j : ℕ) (hj : j ≤ n) :
    |martPartial d j ω| ≤ martMax d n ω := by
  exact Finset.le_sup' (fun i : Fin (n+1) => |martPartial d i.val ω|)
    (Finset.mem_univ (⟨j,Nat.lt_succ_of_le hj⟩ : Fin (n+1)))

def suffixSum (f : ℕ → Ω → ℝ) (n b : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ (Finset.range n).filter (fun j => b ≤ j), f j ω

private theorem suffix_sum_split (f : ℕ → Ω → ℝ) (ω : Ω) (n k : ℕ) (hk : k ≤ n) :
    suffixSum f n k ω = martPartial f n ω - martPartial f k ω := by
  have he : ((Finset.range n).filter (fun j => j < k)) = Finset.range k := by
    ext j
    exact ⟨fun h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2,fun h =>
      Finset.mem_filter.mpr ⟨Finset.range_mono hk h,Finset.mem_range.mp h⟩⟩
  have hf := Finset.sum_filter_add_sum_filter_not (s := Finset.range n) (p := fun j => j < k) (f := fun j => f j ω)
  rw [he] at hf
  simp only [not_lt] at hf
  unfold suffixSum martPartial
  linarith only [hf]

/-- U4-S simultaneous budget, before choosing the final cutoff. Negative
block errors are never needed as credits in the prefix being discarded.
The term `d` is the centered block reward, and `err` is the nonnegative
bound on its predictable excess. -/
theorem all_suffixes_charge (reward budget err d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (h : ∀ j < n, reward j ω ≤ budget j ω+err j ω+d j ω)
    (he : ∀ j < n, 0 ≤ err j ω) :
    ∀ k ≤ n, suffixSum reward n k ω ≤ suffixSum budget n k ω+
      (∑ j ∈ Finset.range n, err j ω)+2*martMax d n ω := by
  intro k hk
  let T := (Finset.range n).filter (fun j => k ≤ j)
  have ha : suffixSum reward n k ω ≤ suffixSum budget n k ω+suffixSum err n k ω+suffixSum d n k ω := by
    unfold suffixSum
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have hb : suffixSum err n k ω ≤ ∑ j ∈ Finset.range n, err j ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => he j (Finset.mem_range.mp hj))
  have hc : suffixSum d n k ω ≤ 2*martMax d n ω := by
    rw [suffix_sum_split _ _ _ _ hk]
    have h₁ := (le_abs_self (martPartial d n ω)).trans (martPartial_le_max d n ω n le_rfl)
    have h₂ := (neg_le_abs (martPartial d k ω)).trans (martPartial_le_max d n ω k hk)
    linarith only [h₁,h₂]
  linarith only [ha,hb,hc]

/-- It is legitimate to substitute an arbitrary outcome-dependent cut
in the simultaneous bound, and only then take expectations. This lemma
makes no assertion on the conditional law at the chosen cut. -/
theorem selected_suffix_charge_mean [Fintype Ω] [Nonempty Ω] (p : CycleLaw Ω)
    (reward budget err d : ℕ → Ω → ℝ) (n : ℕ)
    (h : ∀ ω j, j < n → reward j ω ≤ budget j ω+err j ω+d j ω)
    (he : ∀ ω j, j < n → 0 ≤ err j ω)
    (hcross : ∀ a : ℝ, ∀ j < n, p.average (fun ω => if notHit d a j ω then stoppedPartial d a j ω*d j ω else 0) = 0)
    (cut : Ω → ℕ) (hc : ∀ ω, cut ω ≤ n) :
    p.average (fun ω => suffixSum reward n (cut ω) ω) ≤
      p.average (fun ω => suffixSum budget n (cut ω) ω)+
        (∑ j ∈ Finset.range n, p.average (err j))+6*Real.sqrt (1+∑ j ∈ Finset.range n, p.average (fun ω => (d j ω)^2)) := by
  have hpath := finite_avg_mono p (fun ω => all_suffixes_charge reward budget err d n ω (h ω) (he ω) _ (hc ω))
  simp only [finite_avg_add,finite_avg_scale,finite_avg_sum] at hpath
  have hm := mart_max_mean p d n hcross
  linarith only [hpath,hm]

end
end BFAsymptotic
