import BFAsymptotic.TemplateStock
import BFAsymptotic.TemplateDemandVariance
import BFAsymptotic.TemplateBudgetScale

namespace BFAsymptotic
open BFShared WarmSampling RoundedStock
open scoped Classical

noncomputable section

private def prefixEmbed {N h : ℕ} (hh : h ≤ N) : Fin h ↪ Fin N :=
  ⟨Fin.castLE hh,fun _ _ he => Fin.ext (congrArg (fun x : Fin N => x.val) he)⟩

/-- The actual h labels of the first h positions, not a multiset of
rounded values. Distinct labels with equal sizes stay distinct. -/
def prefixLabels (J : Instance) {h : ℕ} (hh : h ≤ J.n) (π : Order J) : Finset (Label J) :=
  Finset.univ.map ((prefixEmbed hh).trans π.toEmbedding)

theorem prefixLabels_card (J : Instance) {h : ℕ} (hh : h ≤ J.n) (π : Order J) :
    (prefixLabels J hh π).card = h := by simp [prefixLabels]

private theorem count_prefixLabels (J : Instance) {h : ℕ} (hh : h ≤ J.n) (π : Order J) (P : Label J → Prop) :
    ((prefixLabels J hh π).filter P).card = (Finset.univ.filter (fun j : Fin h => P (π (j.castLE hh)))).card := by
  let e := (prefixEmbed hh).trans π.toEmbedding
  have he : (prefixLabels J hh π).filter P = (Finset.univ.filter (fun j : Fin h => P (π (j.castLE hh)))).map e := by
    ext i
    simp only [prefixLabels,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,hp⟩; exact ⟨j,hp,rfl⟩
    · rintro ⟨j,hp,rfl⟩; exact ⟨⟨j,rfl⟩,hp⟩
  rw [he,Finset.card_map]

private theorem demand_is_cast (J : Instance) {h : ℕ} (hh : h ≤ J.n) (π : Order J) (P : Label J → Prop) :
    prefixDemand hh P π = ((prefixLabels J hh π).filter P).card := by
  rw [count_prefixLabels]
  unfold prefixDemand markScore
  rw [Finset.sum_boole]

private theorem nat_excess_eq (x y : ℕ) : ((x-y:ℕ):ℝ) = max 0 ((x:ℝ)-y) := by
  by_cases h : y ≤ x
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast Nat.le_of_not_ge h))]

set_option maxHeartbeats 1400000 in
/-- U2 on the actual uniformly permuted block prefix. This bounds the
expectation of the positive part, not the positive part of the mean. -/
theorem prefix_block_budget_excess (J : Instance) (h : ℕ) (hp : 0 < h) (hh : h ≤ J.n) :
    permMean J (fun π => max 0 ((restrictedCost J (prefixLabels J hh π):ℝ)-
      (h:ℝ)*restrictedCost J Finset.univ/J.n)) ≤ 12*(1+(h:ℝ)^(2/3:ℝ)) := by
  let N := J.n
  let g := blockGroupCount h
  have hg : 0 < g := block_group_pos hp
  obtain ⟨R⟩ := rounded_inventory J g hg
  obtain ⟨T⟩ := rounded_stock J R
  let D := restrictedCost J Finset.univ
  let d := (h:ℝ)*D/N
  let b := templateDrawCount h N T.bins
  let A := Bool × Fin g
  let Box := Fin T.bins
  letI : Nonempty Box := ⟨⟨0,T.bins_pos⟩⟩
  let Ω := Order J × (Fin b → Box)
  let p := uniformLaw Ω
  let q := uniformLaw Box
  let X (i : A) (w : Ω) := prefixDemand hh (fun a => R.kind a = i) w.1
  let Y (i : A) (w : Ω) : ℝ := ∑ j, (T.stockHist (w.2 j) i:ℝ)
  have hleft (f : Order J → ℝ) : p.average (fun w => f w.1) = (permLaw N).average f := by
    exact (uniform_product_average (fun w : Ω => f w.1)).trans (by simp only [CycleLaw.average_const]; rfl)
  have hright (f : (Fin b → Box) → ℝ) : p.average (fun w => f w.2) = (q.iid b).average f := by
    rw [show p.average (fun w => f w.2) = (uniformLaw (Fin b → Box)).average f from
      (uniform_product_average (fun w : Ω => f w.2)).trans (by
        change (uniformLaw (Order J)).average (fun _ => (uniformLaw (Fin b → Box)).average f) = _
        exact CycleLaw.average_const _ _)]
    rw [uniform_average_mean,mean_word_eq_iid]
  have hMX (i : A) : p.average (X i) = (h:ℝ)*populationFraction (fun a => R.kind a = i) :=
    (hleft _).trans (prefix_demand_mean hh _)
  have hMY (i : A) : p.average (Y i) = (b:ℝ)*q.average (fun j => (T.stockHist j i:ℝ)) :=
    (hright (fun w => ∑ j : Fin b, (T.stockHist (w j) i:ℝ))).trans
      (iid_sum_average q (fun j => (T.stockHist j i:ℝ)) b)
  have hq (i : A) : q.average (fun j => (T.stockHist j i:ℝ)) =
      (((Finset.univ : Finset (Label J)).filter (fun a => R.kind a = i)).card:ℝ)/T.bins := by
    rw [uniform_average_mean,mean,← Nat.cast_sum,T.stockHist_total_class,Fintype.card_fin]
  have hmean (i : A) : p.average (X i) ≤ p.average (Y i) := by
    rw [hMX,hMY,hq]
    let c := (((Finset.univ : Finset (Label J)).filter (fun a => R.kind a = i)).card:ℝ)
    have hc : populationFraction (fun a => R.kind a = i) = c/N := by
      unfold populationFraction
      rw [Fintype.card_fin]
      apply congrArg (fun S : Finset (Label J) => (S.card:ℝ)/(N:ℝ))
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hc]
    have hn : 0 < (N:ℝ) := by exact_mod_cast J.n_pos
    have ht : 0 < (T.bins:ℝ) := by exact_mod_cast T.bins_pos
    have hb := draw_mean_ge_share h N T.bins
    change (h:ℝ)*(c/N) ≤ (b:ℝ)*(c/T.bins)
    have H := mul_le_mul_of_nonneg_right hb (show 0 ≤ c/T.bins by dsimp [c]; positivity)
    have he : (h:ℝ)*(T.bins:ℝ)/N*(c/T.bins) = (h:ℝ)*(c/N) := by field_simp [hn.ne',ht.ne']
    rwa [he] at H
  have hVX : (∑ i : A, p.average (fun w => (X i w-p.average (X i))^2)) ≤ h := by
    simp only [hMX,X]
    refine le_trans (le_of_eq ?_) (demand_variance_sum hh R.kind)
    apply Finset.sum_congr rfl
    intro i _
    exact hleft (fun π => (prefixDemand hh (fun a => R.kind a = i) π-(h:ℝ)*populationFraction (fun a => R.kind a = i))^2)
  have hVY : (∑ i : A, p.average (fun w => (Y i w-p.average (Y i))^2)) ≤ 9*(b:ℝ) := by
    simp only [hMY,Y]
    refine le_trans (le_of_eq ?_) (iid_template_variance_sum q T.stockHist T.stockHist_total_box b)
    apply Finset.sum_congr rfl
    intro i _
    exact hright (fun w => ((∑ j : Fin b, (T.stockHist (w j) i:ℝ))-(b:ℝ)*q.average (fun j => (T.stockHist j i:ℝ)))^2)
  have hOver := template_expected_overload p X Y hmean
  dsimp only at hOver
  have hVar : p.average (fun w => ∑ i, max 0 (X i w-Y i w)) ≤
      Real.sqrt (2*(g:ℝ))*(Real.sqrt (h:ℝ)+Real.sqrt (9*(b:ℝ))) := by
    simp only [A,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at hOver
    exact hOver.trans (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hVX) (Real.sqrt_le_sqrt hVY)) (Real.sqrt_nonneg _))
  have hBd : d ≤ (b:ℝ) := by
    have hN : (0:ℝ) ≤ N := by positivity
    have hD : (D:ℝ) ≤ T.bins := by exact_mod_cast T.original_le
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) hN).trans (draw_mean_ge_share h N T.bins)
  let f (π : Order J) := max 0 ((restrictedCost J (prefixLabels J hh π):ℝ)-d)
  have hpath (w : Ω) : f w.1 ≤ (b:ℝ)-d+∑ i, max 0 (X i w-Y i w) := by
    let sk (s : DrawSlot T w.2) := R.kind s.2.val
    let x (i : A) := ((prefixLabels J hh w.1).filter (fun a => R.kind a = i)).card
    let y (i : A) := ((Finset.univ : Finset (DrawSlot T w.2)).filter (fun s => sk s = i)).card
    have h := restricted_cost_of_template_counts J (prefixLabels J hh w.1) (T.drawnSlots w.2) R.kind sk (fun a s he => by
      change J.size a ≤ T.slots.size s.2.val ∧ countWeight (J.size a) ≤ countWeight (T.slots.size s.2.val)
      change R.kind a = R.kind s.2.val at he
      rw [T.same,← he,R.role_exact]
      exact ⟨R.up a,le_rfl⟩)
    change restrictedCost J (prefixLabels J hh w.1) ≤ b+(∑ i : A, (x i-y i)) at h
    have hn : ((restrictedCost J (prefixLabels J hh w.1)):ℝ) ≤ b+(∑ i : A, max 0 (X i w-Y i w)) := by
      have h' : ((restrictedCost J (prefixLabels J hh w.1)):ℝ) ≤ b+(∑ i : A, ((x i-y i:ℕ):ℝ)) := by exact_mod_cast h
      refine h'.trans_eq (congrArg (fun z : ℝ => (b:ℝ)+z) ?_)
      apply Finset.sum_congr rfl
      intro i _
      have hx : (x i:ℝ) = X i w := by
        change (x i:ℝ) = prefixDemand hh (fun a => R.kind a = i) w.1
        rw [demand_is_cast]
        apply congrArg (fun F : Finset (Label J) => (F.card:ℝ))
        ext a
        simp only [Finset.mem_filter]
      have hy : (y i:ℝ) = Y i w := by
        dsimp only [y,sk,Y]
        rw [T.draw_hist_total,Nat.cast_sum]
      rw [nat_excess_eq,hx,hy]
    exact template_positive_excess (restrictedCost J (prefixLabels J hh w.1)) (b:ℝ) d
      (∑ i : A, max 0 (X i w-Y i w)) (Finset.sum_nonneg (fun i _ => le_max_left _ _)) hBd hn
  have ha := finite_avg_mono p hpath
  rw [hleft,finite_avg_add,CycleLaw.average_const] at ha
  have hfin := template_budget_scale N h D T.bins J.n_pos hp T.affordable T.bins_le_labels
  dsimp only at hfin
  change permMean J f ≤ _
  have hf : permMean J f = (permLaw N).average f := (uniform_average_mean f).symm
  rw [hf]
  exact ha.trans ((add_le_add_left hVar _).trans hfin)

end
end BFAsymptotic
