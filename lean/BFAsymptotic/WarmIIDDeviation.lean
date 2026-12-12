import BFAsymptotic.WarmRankDeviation

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

/-- The population threshold probability is with respect to all labels,
including any labels deliberately sent beyond the threshold interval. -/
def populationFraction {A : Type*} [Fintype A] (p : A → Prop) : ℝ :=
  (((Finset.univ : Finset A).filter p).card : ℝ) / (Fintype.card A : ℝ)

def wordHits {A : Type*} {h : ℕ} (w : Fin h → A) (p : A → Prop) : ℕ :=
  ((Finset.univ : Finset (Fin h)).filter fun i => p (w i)).card

def iidDeviation {A : Type*} [Fintype A] {h : ℕ} (cut : ℝ → ℝ → Prop)
    (score : A → ℝ) (w : Fin h → A) : ℝ :=
  sSup (Set.range fun z : ℝ => |(wordHits w (fun a => cut (score a) z):ℝ) -
    (h:ℝ)*populationFraction (fun a => cut (score a) z)|)

theorem fraction_bounds {A : Type*} [Fintype A] (p : A → Prop) :
    0 ≤ populationFraction p ∧ populationFraction p ≤ 1 := by
  refine ⟨by unfold populationFraction; positivity,?_⟩
  by_cases h : Fintype.card A = 0
  · simp [populationFraction,h]
  · have hp : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_one hp).2
    exact_mod_cast (Finset.card_filter_le Finset.univ p)

private theorem iidDeviation_ceiling {A : Type*} [Fintype A] {h : ℕ} (cut : ℝ → ℝ → Prop)
    (score : A → ℝ) (w : Fin h → A) (z : ℝ) : |(wordHits w (fun a => cut (score a) z):ℝ) -
      (h:ℝ)*populationFraction (fun a => cut (score a) z)| ≤ h := by
  have h₀ : (wordHits w (fun a => cut (score a) z):ℝ) ≤ h := by
    unfold wordHits
    exact_mod_cast (show ((Finset.univ : Finset (Fin h)).filter (fun i => cut (score (w i)) z)).card ≤ h from by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin h)) (fun i => cut (score (w i)) z))
  obtain ⟨hp₀,hp₁⟩ := fraction_bounds (fun a => cut (score a) z)
  have h₁ := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) h) hp₁
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) hp₀
  exact abs_le.mpr ⟨by linarith only [h₁,Nat.cast_nonneg (α:=ℝ) (wordHits w (fun a => cut (score a) z))],by linarith only [h₀,h₂]⟩

theorem iidDeviation_at {A : Type*} [Fintype A] {h : ℕ} (cut : ℝ → ℝ → Prop)
    (score : A → ℝ) (w : Fin h → A) (z : ℝ) : |(wordHits w (fun a => cut (score a) z):ℝ) -
      (h:ℝ)*populationFraction (fun a => cut (score a) z)| ≤ iidDeviation cut score w :=
  le_csSup ⟨h,by rintro _ ⟨z,rfl⟩; exact iidDeviation_ceiling cut score w z⟩ (Set.mem_range_self z)

theorem iidDeviation_bounds {A : Type*} [Fintype A] {h : ℕ} (cut : ℝ → ℝ → Prop)
    (score : A → ℝ) (w : Fin h → A) : 0 ≤ iidDeviation cut score w ∧ iidDeviation cut score w ≤ h :=
  ⟨(abs_nonneg _).trans (iidDeviation_at cut score w 0),
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨z,rfl⟩; exact iidDeviation_ceiling cut score w z)⟩

private theorem prefix_empirical_eq (N h : ℕ) (hh : h ≤ N) (π : Equiv.Perm (Fin N))
    (cut : ℝ → ℝ → Prop) (score : Fin N → ℝ) :
    iidDeviation cut score (prefixWord N h hh π).val =
      thresholdDeviation cut score h (permutedSet π.symm (Finset.univ.filter (fun i : Fin N => i.val < h))) := by
  let emb : Fin h ↪ Fin N := ⟨(prefixWord N h hh π).val,(prefixWord N h hh π).property⟩
  have hv (j : Fin h) : emb j = π (j.castLE hh) := rfl
  have hc (z : ℝ) : wordHits (prefixWord N h hh π).val (fun a => cut (score a) z) =
      ((permutedSet π.symm (Finset.univ.filter (fun i : Fin N => i.val < h))).filter
        (fun i => cut (score i) z)).card := by
    rw [wordHits, ← Finset.card_map emb]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,permuted_mem]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by rw [hv,π.symm_apply_apply]; exact j.isLt,hj⟩
    · rintro ⟨hi,hz⟩
      let j : Fin h := ⟨(π.symm i).val,hi⟩
      have he : emb j = i := by rw [hv,show j.castLE hh = π.symm i from Fin.ext rfl,π.apply_symm_apply]
      refine ⟨j,?_,he⟩
      change cut (score (emb j)) z
      rw [he]
      exact hz
  unfold iidDeviation thresholdDeviation
  apply congrArg sSup
  apply congrArg Set.range
  funext z
  rw [hc]
  simp only [populationFraction,Fintype.card_fin]
  ring_nf

/-- Replication will make the collision correction arbitrarily small;
for now keep its explicit bound for every finite labelled population. -/
theorem iid_deviation_with_collision (N h : ℕ) (hN : 0 < N) (hh : h ≤ N)
    (score : Fin N → ℝ) (cut : ℝ → ℝ → Prop) (hc : ∀ x y z, x ≤ y → cut y z → cut x z) :
    mean (fun w : Fin h → Fin N => iidDeviation cut score w) ≤ 6*Real.sqrt (1+(h:ℝ))+(h:ℝ)^3/N := by
  let R := (Finset.univ : Finset (Fin N)).filter (fun i => i.val < h)
  have hR : R.card = h := prefix_indices_card N h hh
  let v := fun w : Fin h → Fin N => iidDeviation cut score w
  have he := mean_perm_prefix_error N h hN hh v h (Nat.cast_nonneg _) (iidDeviation_bounds cut score)
  have hn (π : Equiv.Perm (Fin N)) : v (prefixWord N h hh π).val = thresholdDeviation cut score h (permutedSet π.symm R) :=
    prefix_empirical_eq N h hh π cut score
  simp only [hn] at he
  let inv : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) := ⟨Equiv.symm,Equiv.symm,by intro π; rfl,by intro π; rfl⟩
  have hv := mean_comp inv (fun π : Equiv.Perm (Fin N) => thresholdDeviation cut score h (permutedSet π R))
  change mean (fun π : Equiv.Perm (Fin N) => thresholdDeviation cut score h (permutedSet π.symm R)) = _ at hv
  rw [hv] at he
  have hp := threshold_deviation_mean hN R hR score cut hc
  have hm := (abs_le.mp he).2
  have hg : (h:ℝ)*((h:ℝ)^2/(N:ℝ)) = (h:ℝ)^3/(N:ℝ) := by ring
  change mean v ≤ _
  linarith only [hp,hm,hg]

private theorem replica_fraction {A : Type*} [Fintype A] (l : ℕ) (hl : 0 < l)
    {N : ℕ} (e : Fin N ≃ Fin l × A) (p : A → Prop) :
    populationFraction (fun i => p (e i).2) = populationFraction p := by
  let f : {i : Fin N // p (e i).2} ≃ Fin l × {a : A // p a} := {
    toFun := fun i => ((e i.val).1,⟨(e i.val).2,i.property⟩)
    invFun := fun q => ⟨e.symm (q.1,q.2.val),by simpa using q.2.property⟩
    left_inv := fun i => Subtype.ext (by simp)
    right_inv := fun q => Prod.ext (by simp) (Subtype.ext (by simp)) }
  have hN := Fintype.card_congr e
  have hp := Fintype.card_congr f
  simp only [Fintype.card_prod,Fintype.card_fin] at hN hp
  unfold populationFraction
  rw [← Fintype.card_subtype,← Fintype.card_subtype,Fintype.card_fin,hp,hN,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast hl.ne')

private theorem replica_words_mean {A : Type*} [Fintype A] {N l h : ℕ}
    (hl : 0 < l) (e : Fin N ≃ Fin l × A) (f : (Fin h → A) → ℝ) :
    mean (fun w : Fin h → Fin N => f (fun j => (e (w j)).2)) = mean f := by
  let p (w : Fin h → Fin N) : Fin h → A := fun j => (e (w j)).2
  have hc (v : Fin h → A) : Fintype.card {w // p w = v} = l^h := by
    let d : {w // p w = v} ≃ (Fin h → Fin l) := {
      toFun := fun w j => (e (w.val j)).1
      invFun := fun c => ⟨fun j => e.symm (c j,v j),by funext j; simp [p]⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext j
        apply e.injective
        have h : (e (w.val j)).2 = v j := congrFun w.property j
        rw [e.apply_symm_apply]
        exact Prod.ext rfl h.symm
      right_inv := by intro c; funext j; simp }
    simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr d
  exact uniform_mean_of_constant_fibers p (l^h) (pow_pos hl _) hc f

private theorem replica_deviation_eq {A : Type*} [Fintype A] {h N l : ℕ} (hl : 0 < l)
    (e : Fin N ≃ Fin l × A) (cut : ℝ → ℝ → Prop) (score : A → ℝ) (w : Fin h → Fin N) :
    iidDeviation cut (fun i => score (e i).2) w = iidDeviation cut score (fun j => (e (w j)).2) := by
  unfold iidDeviation
  apply congrArg sSup
  apply congrArg Set.range
  funext z
  have hp := replica_fraction l hl e (fun a : A => cut (score a) z)
  rw [hp]
  rfl

/-- Uniform iid empirical discrepancy over every threshold, without a
factor depending on the number of distinct sizes. Replicate each label
before the finite no-replacement coupling; no limit or continuous
randomization is needed. This works for both ordinary and sentinel
(unreserved) scores. -/
theorem iid_threshold_deviation_mean {A : Type*} [Fintype A] [Nonempty A] (h : ℕ)
    (score : A → ℝ) (cut : ℝ → ℝ → Prop) (hc : ∀ x y z, x ≤ y → cut y z → cut x z) :
    mean (fun w : Fin h → A => iidDeviation cut score w) ≤ 10*Real.sqrt (h:ℝ) := by
  by_cases hz : h = 0
  · subst h
    exact (mean_mono (fun w : Fin 0 → A => (iidDeviation_bounds cut score w).2)).trans (by simp [mean_const])
  let l := (h+1)^3
  let N := l*Fintype.card A
  have hl : 0 < l := by positivity
  have ha : 0 < Fintype.card A := Fintype.card_pos
  have hN : 0 < N := Nat.mul_pos hl ha
  have hh : h ≤ N := by
    have hp : h ≤ l := (Nat.le_succ _).trans (by simp [l,pow_succ'])
    exact hp.trans (Nat.le_mul_of_pos_right _ ha)
  let e : Fin N ≃ Fin l × A := (finCongr (by simp [N])).trans (Fintype.equivFin _).symm
  let score' (i : Fin N) := score (e i).2
  have hm := iid_deviation_with_collision N h hN hh score' cut hc
  have he (w : Fin h → Fin N) : iidDeviation cut score' w = iidDeviation cut score (fun j => (e (w j)).2) :=
    replica_deviation_eq hl e cut score w
  have hv := congrArg (fun f : (Fin h → Fin N) → ℝ => mean f) (funext he)
  have hmean : mean (fun w : Fin h → Fin N => iidDeviation cut score' w) =
      mean (fun v : Fin h → A => iidDeviation cut score v) :=
    hv.trans (replica_words_mean hl e (fun v : Fin h → A => iidDeviation cut score v))
  rw [hmean] at hm
  have hcube : (h:ℝ)^3/(N:ℝ) ≤ 1 := by
    have hp : h^3 ≤ l := by dsimp [l]; gcongr; omega
    have hN' : h^3 ≤ N := hp.trans (Nat.le_mul_of_pos_right _ ha)
    exact (div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hN')
  have h₁ : (1:ℝ) ≤ h := by exact_mod_cast (Nat.pos_of_ne_zero hz)
  have h₂ : 1 ≤ Real.sqrt (h:ℝ) := by simpa using Real.sqrt_le_sqrt h₁
  have h₃ : Real.sqrt (1+(h:ℝ)) ≤ (3/2:ℝ)*Real.sqrt (h:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith only [h₁]
  linarith only [hm,hcube,h₂,h₃]

end
end BFAsymptotic.WarmSampling
