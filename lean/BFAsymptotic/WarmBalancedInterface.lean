import BFAsymptotic.WarmPopulationMax
import BFAsymptotic.WarmNestedHall

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

theorem subtype_filter_card {α : Type*} [DecidableEq α] (P : Finset α) (f : α → Prop) [DecidablePred f] :
    ((Finset.univ : Finset ↥P).filter (fun i => f i.val)).card = (P.filter f).card := by
  rw [← Fintype.card_subtype,← Fintype.card_coe]
  apply Fintype.card_congr
  exact ⟨fun i => ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,i.property⟩⟩,
    fun i => ⟨⟨i.val,(Finset.mem_filter.mp i.property).1⟩,(Finset.mem_filter.mp i.property).2⟩,
    fun _ => rfl,fun _ => rfl⟩

private theorem compl_prefix_count {n : ℕ} (P : Finset (Fin n)) (j : ℕ) (hj : j ≤ n) :
    prefixCount Pᶜ j + prefixCount P j = j := by
  let U := (Finset.univ : Finset (Fin n)).filter fun i => i.val < j
  have h1 : U.filter (· ∈ P) = P.filter (fun i => i.val < j) := by ext i; simp [U,and_comm]
  have h2 : U.filter (· ∉ P) = Pᶜ.filter (fun i => i.val < j) := by ext i; simp [U,and_comm]
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := U) (· ∈ P)
  rw [h1,h2,show U.card = j from prefix_indices_card n j hj] at h
  change prefixCount P j+prefixCount Pᶜ j = j at h
  omega

/-- All supplies and demands are compatible except for the strict clock
order. Both sides refer to labelled positions, not just sign values. -/
def bridgeMatch {n : ℕ} (D : Finset (Fin n)) : ℕ :=
  nestedMatch (fun s : ↥Dᶜ => -(s.val.val:ℝ)) (fun d : ↥D => 1-(d.val.val:ℝ))

theorem bridgeMatched_iff {n : ℕ} (D : Finset (Fin n)) (b : ↥Dᶜ) (d : ↥D) :
    1-(d.val.val:ℝ) ≤ -(b.val.val:ℝ) ↔ b.val < d.val := by
  have he : (1-(d.val.val:ℝ) ≤ -(b.val.val:ℝ)) ↔ (b.val.val:ℝ)+1 ≤ d.val.val := by
    constructor <;> intro h <;> linarith only [h]
  rw [he]
  exact_mod_cast (show b.val.val+1 ≤ d.val.val ↔ b.val < d.val from Iff.rfl)

/-- Realize the maximum by a partial injection of strictly later needs to
supplies. Rank grouping separately gives the physical room inequality. -/
theorem bridgeMatch_realized {n : ℕ} (D : Finset (Fin n)) :
    ∃ U : Finset ↥D, bridgeMatch D ≤ U.card ∧ ∃ f : ↥U ↪ ↥Dᶜ,
      ∀ u : ↥U, (f u).val < u.val.val := by
  obtain ⟨U,hU,f,hf⟩ := nestedMatch_exists (fun s : ↥Dᶜ => -(s.val.val:ℝ)) (fun d : ↥D => 1-(d.val.val:ℝ))
  exact ⟨U,hU,f,fun u => (bridgeMatched_iff D (f u) u.val).mp (hf u)⟩

private theorem at_demand_counts {n : ℕ} (P : Finset (Fin n)) (d : ↥P) :
    ((Finset.univ : Finset ↥Pᶜ).filter (fun s => 1-(d.val.val:ℝ) ≤ -(s.val.val:ℝ))).card +
      ((Finset.univ : Finset ↥P).filter (fun e => 1-(e.val.val:ℝ) < 1-(d.val.val:ℝ))).card +
       prefixCount P (d.val.val+1) = prefixCount Pᶜ (d.val.val+1)+P.card := by
  have h₁ : ((Finset.univ : Finset ↥Pᶜ).filter (fun s => 1-(d.val.val:ℝ) ≤ -(s.val.val:ℝ))).card =
      prefixCount Pᶜ (d.val.val+1) := by
    have he : (fun s : ↥Pᶜ => 1-(d.val.val:ℝ) ≤ -(s.val.val:ℝ)) = fun s => s.val.val < d.val.val+1 := by
      funext s
      apply propext
      rw [bridgeMatched_iff]
      have hn : s.val ≠ d.val := fun h => (Finset.mem_compl.mp s.property) (h.symm ▸ d.property)
      have hnn : s.val.val ≠ d.val.val := fun h => hn (Fin.ext h)
      change s.val.val < d.val.val ↔ s.val.val < d.val.val+1
      omega
    have hg : ((Finset.univ : Finset ↥Pᶜ).filter (fun s => 1-(d.val.val:ℝ) ≤ -(s.val.val:ℝ))) =
        Finset.univ.filter (fun s : ↥Pᶜ => s.val.val < d.val.val+1) := by
      ext s; simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using Iff.of_eq (congrFun he s)
    rw [hg]
    exact subtype_filter_card Pᶜ (fun s : Fin n => s.val < d.val.val+1)
  have h₂ : ((Finset.univ : Finset ↥P).filter (fun e => 1-(e.val.val:ℝ) < 1-(d.val.val:ℝ))).card =
      (P.filter (fun e => ¬ e.val < d.val.val+1)).card := by
    have he : (fun e : ↥P => 1-(e.val.val:ℝ) < 1-(d.val.val:ℝ)) = fun e => ¬ e.val.val < d.val.val+1 := by
      funext e
      apply propext
      rw [sub_lt_sub_iff_left,not_lt]
      exact_mod_cast (show d.val.val < e.val.val ↔ d.val.val+1 ≤ e.val.val from Iff.rfl)
    have hg : ((Finset.univ : Finset ↥P).filter (fun e => 1-(e.val.val:ℝ) < 1-(d.val.val:ℝ))) =
        Finset.univ.filter (fun e : ↥P => ¬ e.val.val < d.val.val+1) := by
      ext e; simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using Iff.of_eq (congrFun he e)
    rw [hg]
    exact subtype_filter_card P (fun s : Fin n => ¬ s.val < d.val.val+1)
  rw [h₁,h₂]
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := P) (fun e => e.val < d.val.val+1)
  simp only [prefixCount]
  omega

/-- A balanced relative order loses at most twice its maximum centered
prefix discrepancy. This is a deterministic nested Hall bound, not a
count of original partners in favourable order. -/
theorem balanced_deficit_le_peak (q : ℕ) (P : Finset (Fin (q+q))) (hq : P.card = q) :
    (q:ℝ)-bridgeMatch P ≤ 2*populationPeak q P := by
  by_cases hz : q = 0
  · subst q
    have hn : 0 ≤ populationPeak 0 P := (abs_nonneg _).trans (prefix_le_populationPeak P 0)
    simp only [Nat.cast_zero,zero_sub]
    exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (mul_nonneg (by norm_num) hn)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have hscale : (q:ℝ)/(q+q:ℕ) = 1/2 := by
    push_cast
    apply (div_eq_div_iff (by positivity) (by norm_num)).2
    ring
  have hn : 0 ≤ populationPeak q P := (abs_nonneg _).trans (prefix_le_populationPeak P 0)
  let M := bridgeMatch P
  by_contra! hbad
  have hMq : M+1 ≤ Fintype.card ↥P := by
    have hm : (M:ℝ) < q := by linarith only [hn,hbad]
    rw [Fintype.card_coe,hq]
    exact Nat.succ_le_of_lt (by exact_mod_cast hm)
  have hhall : FitsSome (fun s : ↥Pᶜ => -(s.val.val:ℝ)) (fun d : ↥P => 1-(d.val.val:ℝ)) (M+1) := by
    apply nested_hall_at_demands _ _ _ hMq
    intro d
    let j := d.val.val+1
    have hj : j ≤ q+q := Nat.succ_le_of_lt d.val.isLt
    have hdev := prefix_le_populationPeak (r := q) P ⟨j,by omega⟩
    have hp : (prefixCount P j:ℝ)-(j:ℝ)/2 ≤ populationPeak q P := by
      change |(prefixCount P j:ℝ)-(j:ℝ)*((q:ℝ)/(q+q:ℕ))| ≤ populationPeak q P at hdev
      rw [hscale] at hdev
      linarith only [(le_abs_self ((prefixCount P j:ℝ)-(j:ℝ)/2)).trans (by simpa [div_eq_mul_inv] using hdev)]
    have hcount := at_demand_counts P d
    have hprefix := compl_prefix_count P j hj
    rw [hq] at hcount
    let H := ((Finset.univ : Finset ↥Pᶜ).filter (fun s => 1-(d.val.val:ℝ) ≤ -(s.val.val:ℝ))).card +
      ((Finset.univ : Finset ↥P).filter (fun e => 1-(e.val.val:ℝ) < 1-(d.val.val:ℝ))).card
    change M+1 ≤ H
    have hcounts : H+2*prefixCount P j = j+q := by
      change H+prefixCount P j = prefixCount Pᶜ j+q at hcount
      omega
    have hd1 : (H:ℝ)+2*prefixCount P j = j+q := by exact_mod_cast hcounts
    by_contra! h
    have hle : (H:ℝ) ≤ M := by exact_mod_cast (show H ≤ M by omega)
    linarith only [hd1,hp,hbad,hle]
  have hm : M+1 ≤ M := Nat.le_findGreatest hMq hhall
  omega

/-- Independent audit for the expected loss of one pair of consecutive
full rank groups under uniform relative label order. -/
theorem balanced_interface_mean (q : ℕ) (R : Finset (Fin (q+q))) (hr : R.card = q) :
    mean (fun π : Equiv.Perm (Fin (q+q)) => (q:ℝ)-bridgeMatch (permutedSet π R)) ≤ 12*Real.sqrt (1+(q:ℝ)) := by
  by_cases h : q = 0
  · subst q
    have hf (π : Equiv.Perm (Fin (0+0))) : (0:ℝ)-bridgeMatch (permutedSet π R) ≤ 0 := sub_nonpos.mpr (Nat.cast_nonneg _)
    have he := mean_mono hf
    rw [mean_const] at he
    simp only [Nat.cast_zero,add_zero,Real.sqrt_one,mul_one]
    exact he.trans (by norm_num)
  · have hm := population_peak_mean (q+q) q (by omega) R hr
    have hle := mean_mono (fun π : Equiv.Perm (Fin (q+q)) => balanced_deficit_le_peak q (permutedSet π R) (by simpa [permutedSet] using hr))
    have he : mean (fun π : Equiv.Perm (Fin (q+q)) => 2*populationPeak q (permutedSet π R)) =
        2*mean (fun π : Equiv.Perm (Fin (q+q)) => populationPeak q (permutedSet π R)) := by
      simp only [mean,← Finset.mul_sum,mul_div_assoc]
    rw [he] at hle
    linarith only [hle,hm]

end
end BFAsymptotic.WarmSampling
