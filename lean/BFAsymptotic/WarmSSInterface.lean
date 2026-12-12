import BFAsymptotic.WarmIIDDeviation
import BFAsymptotic.WarmBalancedInterface

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

variable {A : Type*} [Fintype A]

def pairRoom (size : A → ℝ) (q : A × A) : ℝ := 1-size q.1-size q.2

def unreservedScore (size : A → ℝ) (reserved : A → Prop) (a : A) : ℝ :=
  if reserved a then 2 else size a

/-- Right survival for rooms and a strict lower sub-CDF for unreserved
requests. A reserved label is counted in the denominator, not in a
second demand pool. -/
def ssProfile (size : A → ℝ) (reserved : A → Prop) (z : ℝ) : ℝ :=
  populationFraction (fun q : A × A => z ≤ pairRoom size q) +
    2*populationFraction (fun a => ¬ reserved a ∧ size a < z)

def ssKappa (size : A → ℝ) (reserved : A → Prop) : ℝ :=
  min 1 (⨅ z : Set.Icc (0:ℝ) 1, ssProfile size reserved z.val)

private theorem profile_nonneg (size : A → ℝ) (reserved : A → Prop) (z : ℝ) : 0 ≤ ssProfile size reserved z := by
  unfold ssProfile
  exact add_nonneg (fraction_bounds _).1 (mul_nonneg (by norm_num) (fraction_bounds _).1)

private theorem kappa_le_profile (size : A → ℝ) (reserved : A → Prop) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ssKappa size reserved ≤ ssProfile size reserved z := by
  have h : BddBelow (Set.range fun z : Set.Icc (0:ℝ) 1 => ssProfile size reserved z.val) :=
    ⟨0,by rintro _ ⟨x,rfl⟩; exact profile_nonneg size reserved x.val⟩
  exact (min_le_right _ _).trans (ciInf_le h ⟨z,hz⟩)

def eligibleIndices (reserved : A → Prop) {g : ℕ} (v : Fin (2*g) → A) : Finset (Fin (2*g)) :=
  Finset.univ.filter fun i => ¬ reserved (v i)

def ssMatch (size : A → ℝ) (reserved : A → Prop) {g : ℕ}
    (w : Fin g → A × A) (v : Fin (2*g) → A) : ℕ :=
  nestedMatch (fun j => pairRoom size (w j))
    (fun i : ↥(eligibleIndices reserved v) => size (v i.val))

omit [Fintype A] in
private theorem eligible_hits {g : ℕ} (size : A → ℝ) (reserved : A → Prop) (v : Fin (2*g) → A) (z : ℝ)
    (hz : z ≤ 1) :
    ((Finset.univ : Finset ↥(eligibleIndices reserved v)).filter (fun i => size (v i.val) < z)).card =
      wordHits v (fun a => unreservedScore size reserved a < z) := by
  rw [subtype_filter_card (eligibleIndices reserved v) (fun i => size (v i) < z)]
  unfold eligibleIndices wordHits
  apply congrArg Finset.card
  ext i
  by_cases h : reserved (v i) <;> simp [unreservedScore,h,not_lt_of_ge (show z ≤ 2 by linarith)]

private theorem fraction_unreserved (size : A → ℝ) (reserved : A → Prop) (z : ℝ) (hz : z ≤ 1) :
    populationFraction (fun a => unreservedScore size reserved a < z) =
      populationFraction (fun a => ¬ reserved a ∧ size a < z) := by
  unfold populationFraction
  congr 2
  apply congrArg Finset.card
  ext a
  by_cases h : reserved a <;> simp [unreservedScore,h,not_lt_of_ge (show z ≤ 2 by linarith)]

/-- Deterministic positive-part deficit bound for one interface. At equality
in size the supply count includes the tie; the demand sub-CDF is strict. -/
theorem ss_deficit_le_empirical (size : A → ℝ) (reserved : A → Prop)
    (hs : ∀ a, 0 < size a ∧ size a ≤ 1/2) {g : ℕ} (w : Fin g → A × A) (v : Fin (2*g) → A) :
    max 0 ((g:ℝ)*ssKappa size reserved-(ssMatch size reserved w v:ℝ)) ≤
      iidDeviation (· ≤ ·) (fun q => -pairRoom size q) w +
        iidDeviation (· < ·) (unreservedScore size reserved) v := by
  let a := iidDeviation (· ≤ ·) (fun q => -pairRoom size q) w
  let b := iidDeviation (· < ·) (unreservedScore size reserved) v
  let M := ssMatch size reserved w v
  have ha : 0 ≤ a := (iidDeviation_bounds _ _ _).1
  have hb : 0 ≤ b := (iidDeviation_bounds _ _ _).1
  let f (j : Fin g) := pairRoom size (w j)
  let U := eligibleIndices reserved v
  let hNeed (i : ↥U) := size (v i.val)
  change max 0 ((g:ℝ)*ssKappa size reserved-(M:ℝ)) ≤ a+b
  apply max_le (add_nonneg ha hb)
  by_contra! hbad
  have hcuts (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
      (g:ℝ)*ssKappa size reserved-a-b ≤
        (((Finset.univ : Finset (Fin g)).filter (fun j => z ≤ f j)).card:ℝ)+
        (((Finset.univ : Finset ↥U).filter (fun i => hNeed i < z)).card:ℝ) := by
    have hs₁ := iidDeviation_at (· ≤ ·) (fun q : A × A => -pairRoom size q) w (-z)
    have h₁ : |(((Finset.univ : Finset (Fin g)).filter (fun j => z ≤ f j)).card:ℝ)-
        (g:ℝ)*populationFraction (fun q : A × A => z ≤ pairRoom size q)| ≤ a := by
      simpa only [wordHits,neg_le_neg_iff,f,a] using hs₁
    have hs₂ := iidDeviation_at (· < ·) (unreservedScore size reserved) v z
    rw [fraction_unreserved size reserved z hz.2] at hs₂
    have h₂ : |(((Finset.univ : Finset ↥U).filter (fun i => hNeed i < z)).card:ℝ)-
        (2*(g:ℝ))*populationFraction (fun a => ¬ reserved a ∧ size a < z)| ≤ b := by
      rw [show (((Finset.univ : Finset ↥U).filter (fun i => hNeed i < z)).card) =
        wordHits v (fun a => unreservedScore size reserved a < z) from eligible_hits size reserved v z hz.2]
      simpa only [Nat.cast_mul,Nat.cast_ofNat,b] using hs₂
    have hk := mul_le_mul_of_nonneg_left (kappa_le_profile size reserved z hz) (Nat.cast_nonneg (α:=ℝ) g)
    unfold ssProfile at hk
    linarith only [hk,(abs_le.mp h₁).1,(abs_le.mp h₂).1]
  have hAll : (g:ℝ)*ssKappa size reserved-a-b ≤ (Fintype.card ↥U:ℝ) := by
    have hh (j : Fin g) : ¬ (1:ℝ) ≤ f j := by
      have hu := (hs (w j).1).1
      have hv := (hs (w j).2).1
      dsimp [f,pairRoom]; linarith only [hu,hv]
    have hi (i : ↥U) : hNeed i < 1 := (hs (v i.val)).2.trans_lt (by norm_num)
    simpa only [Finset.filter_false_of_mem (fun j _ => hh j),Finset.filter_true_of_mem (fun i _ => hi i),
      Finset.card_empty,Finset.card_univ,Nat.cast_zero,zero_add] using hcuts 1 (by norm_num)
  have hK : M+1 ≤ Fintype.card ↥U := by
    have ht : (M:ℝ) < Fintype.card ↥U := by linarith only [hbad,hAll]
    exact Nat.succ_le_of_lt (by exact_mod_cast ht)
  have hm : FitsSome f hNeed (M+1) := by
    apply nested_hall_at_demands f hNeed _ hK
    intro d
    have hcut := hcuts (hNeed d) ⟨(hs (v d.val)).1.le,(hs (v d.val)).2.trans (by norm_num)⟩
    have hh : (M:ℝ) < ((Finset.univ.filter fun j : Fin g => hNeed d ≤ f j).card:ℝ)+
      ((Finset.univ.filter fun i : ↥U => hNeed i < hNeed d).card:ℝ) := by linarith only [hcut,hbad]
    exact Nat.succ_le_of_lt (by exact_mod_cast hh)
  have hh : M+1 ≤ M := Nat.le_findGreatest hK hm
  omega

private theorem mean_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    mean (fun i => f i+g i) = mean f+mean g := by simp only [mean,Finset.sum_add_distrib,add_div]

/-- The two independent arrays of a predetermined SS interface have
expected positive deficit at most 25√g. This statement has no event
of eventual completion: that logic belongs to the calendar accounting. -/
theorem ss_deficit_mean [Nonempty A] (size : A → ℝ) (reserved : A → Prop)
    (hs : ∀ a, 0 < size a ∧ size a ≤ 1/2) (g : ℕ) :
    mean (fun w : Fin g → A × A => mean (fun v : Fin (2*g) → A =>
      max 0 ((g:ℝ)*ssKappa size reserved-(ssMatch size reserved w v:ℝ)))) ≤ 25*Real.sqrt (g:ℝ) := by
  let a (w : Fin g → A × A) := iidDeviation (· ≤ ·) (fun q => -pairRoom size q) w
  let b (v : Fin (2*g) → A) := iidDeviation (· < ·) (unreservedScore size reserved) v
  have ha := iid_threshold_deviation_mean g (fun q : A × A => -pairRoom size q) (· ≤ ·) (fun x _ _ h₁ h₂ => h₁.trans h₂)
  have hb := iid_threshold_deviation_mean (2*g) (unreservedScore size reserved) (· < ·) (fun x _ _ h₁ h₂ => h₁.trans_lt h₂)
  have h := mean_mono (fun w : Fin g → A × A => mean_mono (fun v => ss_deficit_le_empirical size reserved hs w v))
  change _ ≤ mean (fun w => mean (fun v => a w+b v)) at h
  simp only [mean_add,mean_const] at h
  have hg : Real.sqrt ((2*g:ℕ):ℝ) ≤ (3/2:ℝ)*Real.sqrt (g:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) g]
  change mean a ≤ _ at ha
  change mean b ≤ _ at hb
  linarith only [h,ha,hb,hg]

end
end BFAsymptotic.WarmSampling
