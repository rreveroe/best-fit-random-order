import BFAsymptotic.TemplateProbability
import BFAsymptotic.WarmIIDDeviation

namespace BFAsymptotic
open WarmSampling
open scoped Classical

noncomputable section

abbrev permLaw (N : ℕ) := uniformLaw (Equiv.Perm (Fin N))

def markScore {N : ℕ} (P : Fin N → Prop) (i : Fin N) : ℝ := if P i then 1 else 0

def prefixDemand {N h : ℕ} (hh : h ≤ N) (P : Fin N → Prop) (π : Equiv.Perm (Fin N)) : ℝ :=
  ∑ j : Fin h, markScore P (π (j.castLE hh))

private theorem avg_reindex {N : ℕ} (e : Equiv.Perm (Fin N)) (F : Equiv.Perm (Fin N) → ℝ) :
    (permLaw N).average (fun π => F (e.trans π)) = (permLaw N).average F := by
  simp only [permLaw,uniform_average_mean]
  exact mean_comp ⟨fun π => e.trans π,fun π => e.symm.trans π,
    fun π => Equiv.ext (fun i => by simp),fun π => Equiv.ext (fun i => by simp)⟩ F

private theorem markScore_sq {N : ℕ} (P : Fin N → Prop) (i : Fin N) : (markScore P i)^2 = markScore P i := by
  unfold markScore
  split <;> norm_num

private theorem markScore_bounds {N : ℕ} (P : Fin N → Prop) (i : Fin N) : 0 ≤ markScore P i ∧ markScore P i ≤ 1 := by
  unfold markScore
  split <;> norm_num

private theorem avg_mark_pos {N : ℕ} (P : Fin N → Prop) (i : Fin N) :
    (permLaw N).average (fun π => markScore P (π i)) = populationFraction P := by
  let p := permLaw N
  let f := markScore P
  let a := p.average (fun π => f (π i))
  have hi (j : Fin N) : p.average (fun π => f (π j)) = a := by
    have hh := avg_reindex (Equiv.swap i j) (fun π => f (π i))
    simpa only [Equiv.trans_apply,Equiv.swap_apply_left] using hh
  have hsum : (N:ℝ)*a = ∑ j, f j := by
    calc
      _ = ∑ j : Fin N, p.average (fun π => f (π j)) := by
        simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = p.average (fun π : Equiv.Perm (Fin N) => ∑ j, f (π j)) :=
        (finite_avg_sum p Finset.univ (fun j π => f (π j))).symm
      _ = _ := by simp only [Equiv.sum_comp,CycleLaw.average_const]
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  unfold populationFraction
  change a = _
  rw [Fintype.card_fin]
  refine (eq_div_iff hn.ne').2 ?_
  simpa only [mul_comm, f, markScore, Finset.sum_boole] using hsum

/-- Marginal mean under the actual without-replacement draw. -/
theorem prefix_demand_mean {N h : ℕ} (hh : h ≤ N) (P : Fin N → Prop) :
    (permLaw N).average (prefixDemand hh P) = (h:ℝ)*populationFraction P := by
  unfold prefixDemand
  rw [finite_avg_sum]
  simp only [avg_mark_pos,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem avg_center_product {Ω : Type*} [Fintype Ω] (p : CycleLaw Ω) (f g : Ω → ℝ) (mu : ℝ)
    (hf : p.average f = mu) (hg : p.average g = mu) :
    p.average (fun x => (f x-mu)*(g x-mu)) = p.average (fun x => f x*g x)-mu^2 := by
  have he (x : Ω) : (f x-mu)*(g x-mu) = f x*g x+(-mu)*f x+(-mu)*g x+mu^2 := by ring
  simp only [he,finite_avg_add,finite_avg_scale,CycleLaw.average_const,hf,hg]
  ring

/-- Distinct sampled positions have nonpositive covariance for a common
mark. The sum over all partners fixes the joint inclusion mean, so no
assumption on independence of type counts is involved. -/
private theorem avg_mark_pair_le {N : ℕ} (P : Fin N → Prop) (i j : Fin N) (hij : i ≠ j) :
    (permLaw N).average (fun π => markScore P (π i)*markScore P (π j)) ≤ (populationFraction P)^2 := by
  let p := permLaw N
  let f := markScore P
  let μ := populationFraction P
  let v := p.average (fun π => f (π i)*f (π j))
  let T := (Finset.univ : Finset (Fin N)).erase i
  have he (k : Fin N) (hk : k ∈ T) : p.average (fun π => f (π i)*f (π k)) = v := by
    have hik : i ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
    have hs := avg_reindex (Equiv.swap j k) (fun π => f (π i)*f (π j))
    simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hij hik,Equiv.swap_apply_left] using hs
  have hT : T.card = N-1 := by simp [T]
  have hsum : (∑ z, f z) = (N:ℝ)*μ := by
    simp only [μ,populationFraction,f,markScore,Finset.sum_boole,Fintype.card_fin]
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
    field_simp [hn]
  have hsplit (π : Equiv.Perm (Fin N)) : (∑ k ∈ T, f (π i)*f (π k)) = ((N:ℝ)*μ-1)*f (π i) := by
    rw [← Finset.mul_sum]
    have hx : (∑ k ∈ T, f (π k))+f (π i) = (N:ℝ)*μ := by
      dsimp only [T]
      rw [Finset.sum_erase_add _ (fun k => f (π k)) (Finset.mem_univ i),Equiv.sum_comp,hsum]
    have hsq := markScore_sq P (π i)
    change (f (π i))^2 = f (π i) at hsq
    rw [show (∑ k ∈ T, f (π k)) = (N:ℝ)*μ-f (π i) by linarith only [hx]]
    nlinarith only [hsq]
  have htotal : ((N:ℝ)-1)*v = ((N:ℝ)*μ-1)*μ := by
    have hn : 1 ≤ N := Nat.zero_lt_of_lt i.isLt
    calc
      _ = (∑ k ∈ T, p.average (fun π => f (π i)*f (π k))) := by
        rw [show (∑ k ∈ T, p.average (fun π => f (π i)*f (π k))) = ∑ _ ∈ T, v from Finset.sum_congr rfl he]
        simp only [Finset.sum_const,nsmul_eq_mul,hT,Nat.cast_sub hn,Nat.cast_one]
      _ = p.average (fun π => ∑ k ∈ T, f (π i)*f (π k)) := (finite_avg_sum p T _).symm
      _ = _ := by
        simp only [hsplit,finite_avg_scale]
        rw [show p.average (fun π => f (π i)) = μ from avg_mark_pos P i]
  have hn : 1 < N := by
    by_contra! h
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))
  have hn' : 0 < (N:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hn)
  have hb : 0 ≤ μ ∧ μ ≤ 1 := fraction_bounds _
  have hm := mul_le_mul_of_nonneg_left hb.2 hb.1
  change v ≤ μ^2
  apply (mul_le_mul_iff_of_pos_left hn').mp
  nlinarith only [htotal,hm]

theorem prefix_demand_variance {N h : ℕ} (hh : h ≤ N) (P : Fin N → Prop) :
    (permLaw N).average (fun π => (prefixDemand hh P π-(h:ℝ)*populationFraction P)^2) ≤
      (h:ℝ)*populationFraction P := by
  let p := permLaw N
  let μ := populationFraction P
  let z (π : Equiv.Perm (Fin N)) (j : Fin h) := markScore P (π (j.castLE hh))-μ
  have hcenter (π : Equiv.Perm (Fin N)) : prefixDemand hh P π-(h:ℝ)*μ = ∑ j, z π j := by
    simp [prefixDemand,z,Finset.sum_sub_distrib,nsmul_eq_mul]
  have hprod (i j : Fin h) : p.average (fun π => z π i*z π j) ≤ if i = j then μ else 0 := by
    have hi := avg_mark_pos P (i.castLE hh)
    have hj := avg_mark_pos P (j.castLE hh)
    change p.average (fun π => (markScore P (π (i.castLE hh))-μ)*(markScore P (π (j.castLE hh))-μ)) ≤ _
    rw [avg_center_product p _ _ μ hi hj]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      have he (π : Equiv.Perm (Fin N)) : markScore P (π (i.castLE hh))*markScore P (π (i.castLE hh)) = markScore P (π (i.castLE hh)) := by
        rw [← pow_two,markScore_sq]
      rw [show p.average (fun π => markScore P (π (i.castLE hh))*markScore P (π (i.castLE hh))) = μ from
        (congrArg p.average (funext he)).trans hi]
      exact sub_le_self _ (sq_nonneg μ)
    · rw [if_neg h,sub_nonpos]
      exact avg_mark_pair_le P _ _ (fun e => h (Fin.ext (congrArg (fun j : Fin N => j.val) e)))
  have hf (π : Equiv.Perm (Fin N)) : (∑ j, z π j)^2 = ∑ i, ∑ j, z π i*z π j := by
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  change p.average (fun π => (prefixDemand hh P π-(h:ℝ)*μ)^2) ≤ _
  simp only [hcenter,hf,finite_avg_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin h) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin h) _ => hprod i j))
  simpa [Finset.sum_ite_eq,nsmul_eq_mul] using h

/-- Total demand variance for the labelled uniform subset. At population
size one the sample has no randomness; no (N-1) denominator is used. -/
theorem demand_variance_sum {N h : ℕ} {A : Type*} [Fintype A] (hh : h ≤ N) (kind : Fin N → A) :
    (∑ i : A, (permLaw N).average (fun π =>
      (prefixDemand hh (fun a => kind a = i) π-(h:ℝ)*populationFraction (fun a => kind a = i))^2)) ≤ (h:ℝ) := by
  by_cases hn : N = 1
  · subst N
    have hconst (f : Equiv.Perm (Fin 1) → ℝ) : f = fun _ => f (Equiv.refl _) := by
      funext π
      apply congrArg f
      apply Equiv.ext
      intro j
      exact Subsingleton.elim _ _
    have hs (i : A) : prefixDemand hh (fun a => kind a = i) (Equiv.refl _) = (h:ℝ)*populationFraction (fun a => kind a = i) := by
      have h := prefix_demand_mean hh (fun a => kind a = i)
      rw [hconst (prefixDemand hh _),CycleLaw.average_const] at h
      exact h
    have hz (i : A) : (permLaw 1).average (fun π => (prefixDemand hh (fun a => kind a = i) π-(h:ℝ)*populationFraction (fun a => kind a = i))^2) = 0 := by
      rw [hconst (fun π => (prefixDemand hh (fun a => kind a = i) π-(h:ℝ)*populationFraction (fun a => kind a = i))^2),CycleLaw.average_const,hs]
      ring
    simp only [hz,Finset.sum_const_zero,Nat.cast_nonneg]
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun (i : A) _ => prefix_demand_variance hh (fun a => kind a = i))
    have hmass : (∑ i : A, populationFraction (fun a => kind a = i)) ≤ 1 := by
      unfold populationFraction
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      have hc : (∑ i : A, ((Finset.univ.filter (fun a => kind a = i)).card:ℝ)) = (N:ℝ) := by
        rw [← Nat.cast_sum]
        have H := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin N)) (Finset.univ : Finset A) kind
        exact_mod_cast (by simpa using H : (∑ i : A, (Finset.univ.filter (fun a => kind a = i)).card) = N)
      rw [hc,Fintype.card_fin]
      rw [← div_eq_mul_inv]
      exact div_self_le_one _
    rw [← Finset.mul_sum] at hs
    exact hs.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℝ) h))

end
end BFAsymptotic
