import BFAsymptotic.WarmFullBlockMean

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*} {m u h : ℕ} {P : CausalPolicy A m u}

private theorem mean_perm_one {r : ℕ} (j : Fin r) (f : Fin r → ℝ) :
    mean (fun π : Equiv.Perm (Fin r) => f (π j)) = mean f := by
  let p (π : Equiv.Perm (Fin r)) := π j
  let K := Fintype.card {π // p π = j}
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl _,rfl⟩⟩
  have hcard (a : Fin r) : Fintype.card {π // p π = a} = K := by
    let e := Equiv.swap a j
    have hh : e a = j := Equiv.swap_apply_left _ _
    have hh' : e.symm j = a := e.symm_apply_eq.mpr hh.symm
    let f : {π // p π = a} ≃ {π // p π = j} :=
      { toFun := fun π => ⟨π.val.trans e,show e (π.val j) = j by rw [show π.val j = a from π.property,hh]⟩
        invFun := fun π => ⟨π.val.trans e.symm,show e.symm (π.val j) = a by rw [show π.val j = j from π.property,hh']⟩
        left_inv := fun π => Subtype.ext (Equiv.ext (fun z => e.symm_apply_apply (π.val z)))
        right_inv := fun π => Subtype.ext (Equiv.ext (fun z => e.apply_symm_apply (π.val z))) }
    exact Fintype.card_congr f
  exact uniform_mean_of_constant_fibers p K hK hcard f

private theorem mean_indicator_fraction {A : Type*} [Fintype A] (q : A → Prop) :
    mean (fun a : A => if q a then (1:ℝ) else 0) = populationFraction q := by
  unfold mean populationFraction
  rw [Finset.sum_boole]

private theorem small_sites_card_sum {B : Type*} (small : B → Prop) (w : Fin h → B) :
    ((smallSites small w).card:ℝ) = ∑ j : Fin h, if small (w j) then (1:ℝ) else 0 := by
  rw [Finset.sum_boole]
  rfl

namespace BlockWindow
variable (D : BlockWindow P h)

/-- The sharper bound needed by the mass-weighted coefficient transfer:
each formation uses two records in the actual block. It does not require
that the two recorded items turn out to be the two physical seeds. -/
theorem twice_count_le_small {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (w : Fin h → B) (hstop : D.stop ≤ m+u)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    2*D.countWord initial size base label w ≤ (smallSites (fun b => size (label b) ≤ 1/2) w).card := by
  let I := D.runWord initial size base label w
  let R := recordedBefore I D.start D.stop
  let S := smallSites (fun b => size (label b) ≤ 1/2) w
  have hR (t : ↥R) : ∃ j : ↥S, P.calendar (.inl (D.site j.val)) = t.val := by
    obtain ⟨hs,ht,⟨a,ha⟩,_⟩ := (Finset.mem_filter.mp t.property).2
    obtain ⟨i,hi,hval⟩ := P.regular_only initial size (fillWord D.site base (label ∘ w)) t.val a ha.1
    obtain ⟨j,rfl⟩ := (D.sites i).mp (by rw [hi]; exact ⟨hs,ht⟩)
    rw [fillWord_at] at hval
    have hsmall : size (label (w j)) ≤ 1/2 := by rw [show label (w j) = a from hval]; exact ha.2
    exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsmall⟩⟩,hi⟩
  let f (t : ↥R) := Classical.choose (hR t)
  have hf : Function.Injective f := by
    intro i j he
    exact Subtype.ext ((Classical.choose_spec (hR i)).symm.trans
      ((congrArg (fun q : ↥S => P.calendar (.inl (D.site q.val))) he).trans (Classical.choose_spec (hR j))))
  have hRS : R.card ≤ S.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hT : R.card = 2*D.countWord initial size base label w+WarmTrials.credit (phaseBefore I D.start D.stop) :=
    original_clock_trial_balance I (D.runWord_legal initial size base label w hI hA) D.start D.stop hstop
  change 2*D.countWord initial size base label w ≤ S.card
  omega

/-- Expected real formations on the actual fixed-composition word are
bounded by half the expected small arrivals, even with zero small mass. -/
theorem wor_pairs_le_mass {r : ℕ} (hh : h ≤ r) (initial : State) (size : A → ℝ)
    (base : Fin m → A) (label : Fin r → A) (hstop : D.stop ≤ m+u)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    let c (π : Equiv.Perm (Fin r)) := (D.countWord initial size base label (prefixWord r h hh π).val:ℝ)
    0 ≤ mean c ∧ mean c ≤ (h:ℝ)*populationFraction (fun b => size (label b) ≤ 1/2)/2 := by
  dsimp only
  let c (π : Equiv.Perm (Fin r)) := (D.countWord initial size base label (prefixWord r h hh π).val:ℝ)
  let small (b : Fin r) := size (label b) ≤ 1/2
  let p := uniformLaw (Equiv.Perm (Fin r))
  have hp (f : Equiv.Perm (Fin r) → ℝ) : p.average f = mean f := by
    simp only [p,uniformLaw,CycleLaw.average,tsum_fintype,mean,div_eq_mul_inv,← Finset.sum_mul,mul_comm,mul_one]
  refine ⟨?_,?_⟩
  · change 0 ≤ (∑ π, c π)/(Fintype.card (Equiv.Perm (Fin r)):ℝ)
    exact div_nonneg (Finset.sum_nonneg (fun π _ => Nat.cast_nonneg (D.countWord initial size base label (prefixWord r h hh π).val))) (Nat.cast_nonneg _)
  have hx := finite_avg_mono p (fun π => show 2*c π ≤ ((smallSites small (prefixWord r h hh π).val).card:ℝ) from by
    dsimp only [c]
    exact_mod_cast D.twice_count_le_small initial size base label (prefixWord r h hh π).val hstop hI hA)
  rw [finite_avg_scale] at hx
  simp only [small_sites_card_sum] at hx
  rw [finite_avg_sum] at hx
  simp only [hp] at hx
  have hm (j : Fin h) : (mean fun π : Equiv.Perm (Fin r) => if small ((prefixWord r h hh π).val j) then (1:ℝ) else 0) = populationFraction small := by
    exact (mean_perm_one (j.castLE hh) (fun b => if small b then (1:ℝ) else 0)).trans (mean_indicator_fraction small)
  simp only [hm,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
  change mean c ≤ (h:ℝ)*populationFraction small/2
  linarith only [hx]

end BlockWindow
end
end BFAsymptotic.WarmClock
