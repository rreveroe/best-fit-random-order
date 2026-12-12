import BFAsymptotic.WarmFiniteMax
import Mathlib.Logic.Equiv.Fintype

namespace BFAsymptotic.WarmSampling
open CycleLaw
open scoped Classical

noncomputable section

private def bernoulli (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : CycleLaw Bool where
  weight := fun x => if x then p else 1-p
  nonneg := by intro x; cases x <;> simp [hp,sub_nonneg.mpr hp']
  summable := Summable.of_finite
  total := by simp [tsum_fintype]

private def centered (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0)-p

private theorem bernoulli_centered (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulli p hp hp').average (centered p) = 0 := by
  simp [CycleLaw.average,tsum_fintype,bernoulli,centered]
  ring

private theorem bernoulli_variance (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (bernoulli p hp hp').average (fun b => (centered p b)^2) = p*(1-p) := by
  simp [CycleLaw.average,tsum_fintype,bernoulli,centered]
  ring

def prefixCount {n : ℕ} (P : Finset (Fin n)) (j : ℕ) : ℕ := (P.filter fun i => i.val < j).card

def bitSet {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter (fun i => w i = true)

private theorem prefixSum_fin {A : Type*} (z : A → ℝ) {n : ℕ} (w : Fin n → A) (j : ℕ) :
    prefixSum z w j = ∑ i : Fin n, if i.val < j then z (w i) else 0 := by
  induction n generalizing j with
  | zero => simp [prefixSum]
  | succ n ih =>
    cases j with
    | zero => simp [prefixSum]
    | succ j =>
      rw [Fin.sum_univ_succ]
      have he : prefixSum z w (j+1) = z (w 0)+prefixSum z (Fin.tail w) j := by
        simp [prefixSum,List.ofFn_succ]
        rfl
      rw [he,ih]
      simp [Fin.tail]

theorem prefix_indices_card (n j : ℕ) (hj : j ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter fun i => i.val < j).card = j := by
  let f : Fin j ↪ Fin n := ⟨Fin.castLE hj,fun a b hab => Fin.ext (congrArg (fun c : Fin n => c.val) hab)⟩
  have he : (Finset.univ : Finset (Fin j)).map f = (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j) := by
    ext b
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,rfl⟩
      exact a.isLt
    · intro hb
      exact ⟨⟨b.val,hb⟩,Fin.ext rfl⟩
  rw [← he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

private theorem centered_prefix (p : ℝ) {n : ℕ} (w : Fin n → Bool) (j : ℕ) (hj : j ≤ n) :
    prefixSum (centered p) w j = (prefixCount (bitSet w) j:ℝ) - (j:ℝ)*p := by
  rw [prefixSum_fin,← Finset.sum_filter]
  unfold centered
  rw [Finset.sum_sub_distrib,Finset.sum_const, nsmul_eq_mul,prefix_indices_card n j hj]
  rw [Finset.sum_ite,Finset.sum_const,Finset.card_filter]
  -- Reorder the two filters before converting their cardinal.
  have he : ((Finset.univ.filter fun i : Fin n => i.val < j).filter fun i => w i = true) = (bitSet w).filter (fun i => i.val < j) := by
    ext i
    simp [bitSet, and_comm]
  simp [prefixCount,Finset.filter_filter,bitSet,and_comm]

private theorem nested_prefix_diff {n : ℕ} {P Q : Finset (Fin n)} (h : P ⊆ Q) (j : ℕ) :
    0 ≤ (prefixCount Q j:ℝ)-prefixCount P j ∧
      (prefixCount Q j:ℝ)-prefixCount P j ≤ (Q.card:ℝ)-P.card := by
  have h₁ := Finset.card_le_card (Finset.filter_subset_filter _ h : P.filter (fun i => i.val < j) ⊆ Q.filter (fun i => i.val < j))
  have h₂ := Finset.card_le_card (Finset.filter_subset_filter _ h : P.filter (fun i => ¬ i.val < j) ⊆ Q.filter (fun i => ¬ i.val < j))
  have hp := Finset.filter_card_add_filter_neg_card_eq_card (s := P) (fun i => i.val < j)
  have hq := Finset.filter_card_add_filter_neg_card_eq_card (s := Q) (fun i => i.val < j)
  unfold prefixCount
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast h₁)
  · have h' : (Q.filter (fun i => i.val < j)).card+P.card ≤ Q.card+(P.filter (fun i => i.val < j)).card := by omega
    have he : ((Q.filter (fun i => i.val < j)).card:ℝ)+P.card ≤ Q.card+((P.filter (fun i => i.val < j)).card:ℝ) := by exact_mod_cast h'
    linarith only [he]

def permutedSet {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n)) : Finset (Fin n) := P.map π.symm.toEmbedding

@[simp] theorem permuted_mem {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Finset (Fin n)) (i : Fin n) :
    i ∈ permutedSet π P ↔ π i ∈ P := by
  simp [permutedSet]

def populationPeak {n : ℕ} (r : ℕ) (P : Finset (Fin n)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty)
    (fun j : Fin (n+1) => |(prefixCount P j.val:ℝ)-(j.val:ℝ)*((r:ℝ)/n)|)

theorem prefix_le_populationPeak {n r : ℕ} (P : Finset (Fin n)) (j : Fin (n+1)) :
    |(prefixCount P j.val:ℝ)-(j.val:ℝ)*((r:ℝ)/n)| ≤ populationPeak r P :=
  Finset.le_sup' (fun j : Fin (n+1) => |(prefixCount P j.val:ℝ)-(j.val:ℝ)*((r:ℝ)/n)|) (Finset.mem_univ j)

theorem mean_comp {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (f : Y → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  rw [mean,mean,e.sum_comp,Fintype.card_congr e]

private theorem same_card_permutation {n : ℕ} (P Q : Finset (Fin n)) (he : P.card = Q.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, j ∈ P ↔ σ j ∈ Q := by
  let e : ↥P ≃ ↥Q := Classical.choice (Fintype.card_eq.mp (by simpa using he))
  refine ⟨e.extendSubtype,fun j => ?_⟩
  constructor
  · exact fun h => e.extendSubtype_mem j h
  · intro h
    by_contra h'
    exact (e.extendSubtype_not_mem j h') h

private theorem same_card_peak_mean {n : ℕ} (r : ℕ) (P Q : Finset (Fin n)) (he : P.card = Q.card) :
    mean (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π P)) =
      mean (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π Q)) := by
  obtain ⟨σ,hσ⟩ := same_card_permutation P Q he
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨fun π => π.trans σ,fun π => π.trans σ.symm,by intro π; ext j; simp,by intro π; ext j; simp⟩
  rw [← mean_comp e (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π Q))]
  congr 1
  funext π
  congr 1
  ext j
  simp [e,hσ (π j)]

private theorem iid_avg_reindex {A : Type*} [Fintype A] {n : ℕ} (p : CycleLaw A) (π : Equiv.Perm (Fin n))
    (f : (Fin n → A) → ℝ) : (p.iid n).average (fun w => f (w ∘ π)) = (p.iid n).average f := by
  let e : (Fin n → A) ≃ (Fin n → A) :=
    ⟨fun w => w ∘ π.symm,fun w => w ∘ π,by intro w; funext i; simp,by intro w; funext i; simp⟩
  unfold CycleLaw.average
  rw [tsum_fintype,tsum_fintype,← e.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  have he : (p.iid n).weight (e w) = (p.iid n).weight w := by
    simp only [iid_weight_prod]
    exact Equiv.prod_comp π.symm (fun a => p.weight (w a))
  rw [he]
  have hw : e w ∘ π = w := by funext i; simp [e,Function.comp_def]
  simp only [hw]

private theorem average_mean_swap {X Y : Type*} [Fintype X] [Fintype Y] (p : CycleLaw X) (f : X → Y → ℝ) :
    p.average (fun x => mean (f x)) = mean (fun y => p.average (fun x => f x y)) := by
  simp only [CycleLaw.average,mean,tsum_fintype,div_eq_mul_inv,← mul_assoc,← Finset.sum_mul]
  congr 1
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := X)))
  simp [mean,nsmul_eq_mul,mul_comm,h]

/-- Rebalance an independent Bernoulli sample to exactly r marked labels,
then apply a common random permutation. This proves a type-count-free
prefix discrepancy bound for the fixed-size population, including ties
and arbitrary r relative to n. No conditional independent-increment
claim is made for the rebalanced word. -/
theorem population_peak_mean (n r : ℕ) (hn : 0 < n) (R : Finset (Fin n)) (hR : R.card = r) :
    mean (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π R)) ≤ 6*Real.sqrt (1+(r:ℝ)) := by
  let p := (r:ℝ)/n
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hrn : r ≤ n := by
    calc
      r = R.card := hR.symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hp : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hnr.le
  have hp' : p ≤ 1 := (div_le_one hnr).2 (by exact_mod_cast hrn)
  have hnp : (n:ℝ)*p = r := by rw [mul_comm]; exact div_mul_cancel₀ _ hnr.ne'
  let law := bernoulli p hp hp'
  let F (w : Fin n → Bool) := prefixPeak (centered p) n 0 w
  let B := mean (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π R))
  have hcouple (w : Fin n → Bool) : B ≤ mean (fun π : Equiv.Perm (Fin n) => 2*F (w ∘ π)) := by
    let P := bitSet w
    obtain ⟨Q,hQ,hnest⟩ : ∃ Q : Finset (Fin n), Q.card = r ∧ (P ⊆ Q ∨ Q ⊆ P) := by
      by_cases hh : P.card ≤ r
      · obtain ⟨Q,hs,_,hq⟩ := Finset.exists_subsuperset_card_eq (t := Finset.univ) (Finset.subset_univ P) hh (by simpa using hrn)
        exact ⟨Q,hq,Or.inl hs⟩
      · obtain ⟨Q,_,hs,hq⟩ := Finset.exists_subsuperset_card_eq (s := ∅) (Finset.empty_subset P) (by simp) (le_of_not_ge hh)
        exact ⟨Q,hq,Or.inr hs⟩
    rw [show B = mean (fun π : Equiv.Perm (Fin n) => populationPeak r (permutedSet π Q)) from same_card_peak_mean r R Q (hR.trans hQ.symm)]
    apply mean_mono
    intro π
    have hP : bitSet (w ∘ π) = permutedSet π P := by ext i; simp [bitSet,P]
    have hpCard : (permutedSet π P).card = P.card := by simp [permutedSet]
    have hqCard : (permutedSet π Q).card = r := by simp [permutedSet,hQ]
    have hfull : |(P.card:ℝ)-r| ≤ F (w ∘ π) := by
      have h := prefixSum_abs_le_peak (centered p) n 0 (w ∘ π) n
      rw [centered_prefix p _ n le_rfl,hP,hnp] at h
      simpa [F,prefixCount,hpCard] using h
    unfold populationPeak
    apply Finset.sup'_le
    intro j _
    have hcount : |(prefixCount (permutedSet π Q) j.val:ℝ)-prefixCount (permutedSet π P) j.val| ≤ |(P.card:ℝ)-r| := by
      rcases hnest with h | h
      · have hs : permutedSet π P ⊆ permutedSet π Q := fun i hi => (permuted_mem π Q i).mpr (h ((permuted_mem π P i).mp hi))
        obtain ⟨hh,hb⟩ := nested_prefix_diff hs j.val
        rw [hpCard,hqCard] at hb
        rw [abs_of_nonneg hh]
        exact hb.trans (abs_sub_comm (P.card:ℝ) r ▸ le_abs_self ((r:ℝ)-P.card))
      · have hs : permutedSet π Q ⊆ permutedSet π P := fun i hi => (permuted_mem π P i).mpr (h ((permuted_mem π Q i).mp hi))
        obtain ⟨hh,hb⟩ := nested_prefix_diff hs j.val
        rw [hpCard,hqCard] at hb
        rw [abs_sub_comm,abs_of_nonneg hh]
        exact hb.trans (le_abs_self _)
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    have hpre := prefixSum_abs_le_peak (centered p) n 0 (w ∘ π) j.val
    rw [centered_prefix p _ j.val hj,hP,zero_add] at hpre
    have ht := abs_add_le ((prefixCount (permutedSet π Q) j.val:ℝ)-prefixCount (permutedSet π P) j.val)
      ((prefixCount (permutedSet π P) j.val:ℝ)-(j.val:ℝ)*p)
    change |(prefixCount (permutedSet π Q) j.val:ℝ)-(j.val:ℝ)*p| ≤ 2*F (w ∘ π)
    rw [show (prefixCount (permutedSet π Q) j.val:ℝ)-(j.val:ℝ)*p =
      ((prefixCount (permutedSet π Q) j.val:ℝ)-prefixCount (permutedSet π P) j.val)+
      ((prefixCount (permutedSet π P) j.val:ℝ)-(j.val:ℝ)*p) by ring]
    exact ht.trans (by linarith only [hcount,hfull,hpre])
  have h := finite_avg_mono (law.iid n) hcouple
  rw [CycleLaw.average_const,average_mean_swap] at h
  have he (π : Equiv.Perm (Fin n)) : (law.iid n).average (fun w => 2*F (w ∘ π)) = 2*(law.iid n).average F := by
    rw [finite_avg_scale,iid_avg_reindex]
  have hi : mean (fun π : Equiv.Perm (Fin n) => (law.iid n).average (fun w => 2*F (w ∘ π))) = 2*(law.iid n).average F := by
    simp only [he,mean_const]
  rw [hi] at h
  have hm := iid_prefix_peak_mean law (centered p) (bernoulli_centered p hp hp') n
  rw [bernoulli_variance p hp hp',← mul_assoc,hnp] at hm
  have hs := Real.sqrt_le_sqrt (show 1+(r:ℝ)*(1-p) ≤ 1+r by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hp])
  linarith only [h,hm,hs]

end
end BFAsymptotic.WarmSampling
