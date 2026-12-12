import BFAsymptotic.WarmSSInterface
import BFAsymptotic.WarmLSRankScale

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

/-- Only complete interfaces count toward the realized gain. The
potential deficits, in contrast, are indexed by the entire fixed plan. -/
def realizedInterfaces {N : ℕ} (g c : ℕ) (M : Fin N → ℝ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < c/g-1), M j

/-- The actual prefix of completed groups loses at most two groups of
g slots, even if no full comparison interface has completed. The other
losses are dominated by the positive deficits over *all* planned groups. -/
theorem pad_calendar_path {N : ℕ} (g c : ℕ) (hg : 0 < g) (hc : c/g-1 ≤ N)
    (κ : ℝ) (hκ : 0 ≤ κ ∧ κ ≤ 1) (M : Fin N → ℝ) :
    κ*c ≤ realizedInterfaces g c M + 2*(g:ℝ) +
      ∑ j, max 0 ((g:ℝ)*κ-M j) := by
  let I := (Finset.univ : Finset (Fin N)).filter (fun j => j.val < c/g-1)
  let k := c/g-1
  let D (j : Fin N) := max 0 ((g:ℝ)*κ-M j)
  have hI : I.card = k := prefix_indices_card N k hc
  have hle : ((k:ℝ)*(g:ℝ))*κ ≤ realizedInterfaces g c M + ∑ j ∈ I, D j := by
    have h := Finset.sum_le_sum (s := I) (fun j _ => (show (g:ℝ)*κ ≤ M j+D j from
      by have := le_max_right 0 ((g:ℝ)*κ-M j); dsimp [D]; linarith only [this]))
    simp only [Finset.sum_const,Finset.sum_add_distrib,nsmul_eq_mul,hI,← mul_assoc] at h
    exact h
  have hsub : (∑ j ∈ I, D j) ≤ ∑ j, D j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => le_max_left _ _)
  have hmissing : (c:ℝ) ≤ (k:ℝ)*(g:ℝ)+2*(g:ℝ) := by exact_mod_cast rank_drop_two c g hg
  have hm := mul_le_mul_of_nonneg_left hmissing hκ.1
  have hn := mul_le_mul_of_nonneg_left hκ.2 (show 0 ≤ 2*(g:ℝ) by positivity)
  change κ*c ≤ realizedInterfaces g c M+2*(g:ℝ)+∑ j, D j
  linarith only [hle,hsub,hm,hn]

/-- Average over the original finite law. The per-interface premise is
an *unconditional* estimate over each fixed numbered interface, even
one that is never realized; never condition on the random group count. -/
theorem pad_calendar_mean {X : Type*} [Fintype X] (p : CycleLaw X) {N : ℕ}
    (g : ℕ) (hg : 0 < g) (C : X → ℕ) (hmax : ∀ x, C x/g-1 ≤ N)
    (κ : ℝ) (hκ : 0 ≤ κ ∧ κ ≤ 1) (M : X → Fin N → ℝ)
    (hinterface : ∀ j, p.average (fun x => max 0 ((g:ℝ)*κ-M x j)) ≤ 25*Real.sqrt (g:ℝ)) :
    κ*p.average (fun x => (C x:ℝ)) ≤
      p.average (fun x => realizedInterfaces g (C x) (M x)) + 2*(g:ℝ) + 25*N*Real.sqrt (g:ℝ) := by
  have h := finite_avg_mono p (fun x => pad_calendar_path g (C x) hg (hmax x) κ hκ (M x))
  rw [finite_avg_scale,finite_avg_add,finite_avg_add,CycleLaw.average_const,finite_avg_sum] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin N) _ => hinterface j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [h,hs]

end
end BFAsymptotic.WarmSampling
