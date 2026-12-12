import BFAsymptotic.WeakOrderDegree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma

namespace BFAsymptotic

abbrev OntoTiers (m j : ℕ) := { f : Fin m → Fin j // Function.Surjective f }
abbrev TierSubset (k j : ℕ) := {S : Finset (Fin k) // S ∈ (Finset.univ : Finset (Fin k)).powersetCard j}

open Finset

def subsetParam {k j : ℕ} (s : TierSubset k j) : Fin j ↪o Fin k :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

private theorem subsetParam_image {m k j : ℕ} (s : TierSubset k j) (r : OntoTiers m j) :
    univ.image (subsetParam s ∘ r.val) = s.val := by
  ext i
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact s.val.orderEmbOfFin_mem _ _
  · intro h
    let e := s.val.orderIsoOfFin (mem_powersetCard.mp s.property).2
    obtain ⟨a,ha⟩ := r.property (e.symm ⟨i,h⟩)
    exact mem_image.mpr ⟨a,mem_univ _,by change (e (r.val a)).val = i; rw [ha,e.apply_symm_apply]⟩

/-- A fixed weak-order pattern has one filling for each subset of the
appropriate size. The filling is by the increasing bijection. -/
noncomputable def weakOrderFiberEquiv (m k j : ℕ) :
    TierSubset k j × OntoTiers m j ≃ {f : Fin m → Fin k // (univ.image f).card = j} := by
  classical
  refine Equiv.ofBijective (fun x => ⟨subsetParam x.1 ∘ x.2.val,
    by rw [subsetParam_image]; exact (mem_powersetCard.mp x.1.property).2⟩) ⟨?_,?_⟩
  · rintro ⟨s,r⟩ ⟨t,u⟩ h
    have he : (subsetParam s ∘ r.val : Fin m → Fin k) = subsetParam t ∘ u.val := congrArg Subtype.val h
    have hh : s = t := Subtype.ext (by rw [← subsetParam_image s r, ← subsetParam_image t u, he])
    subst t
    congr 1
    apply Subtype.ext
    exact funext (fun i => (subsetParam s).injective (congrFun he i))
  · intro f
    let s : TierSubset k j := ⟨univ.image f.val,mem_powersetCard.mpr ⟨subset_univ _,f.property⟩⟩
    let e := s.val.orderIsoOfFin (mem_powersetCard.mp s.property).2
    let r (i : Fin m) := e.symm ⟨f.val i,mem_image_of_mem _ (mem_univ _)⟩
    have hr : Function.Surjective r := by
      intro x
      have hm := (e x).property
      obtain ⟨i,_,hi⟩ := mem_image.mp hm
      refine ⟨i,e.symm_apply_eq.mpr ?_⟩
      exact Subtype.ext hi
    refine ⟨(s,⟨r,hr⟩),Subtype.ext (funext (fun i => ?_))⟩
    change (e (e.symm _)).val = _
    rw [e.apply_symm_apply]

theorem card_tierSubset (k j : ℕ) : Fintype.card (TierSubset k j) = k.choose j := by
  rw [Fintype.card_coe, card_powersetCard]
  simp

/-- After summing over actual layer assignments of one image size, the
factor is exactly the number of choices of an increasing support. -/
theorem weighted_weak_order_fiber (m k j : ℕ) (f : (Fin m → Fin k) → ℚ) (g : OntoTiers m j → ℚ)
    (h : ∀ s : TierSubset k j, ∀ r : OntoTiers m j, f (subsetParam s ∘ r.val) = g r) :
    (∑ x : {u : Fin m → Fin k // (univ.image u).card = j}, f x.val) =
      (k.choose j : ℚ) * ∑ r : OntoTiers m j, g r := by
  classical
  rw [← (weakOrderFiberEquiv m k j).sum_comp (fun x => f x.val), Fintype.sum_prod_type]
  have he (s : TierSubset k j) (r : OntoTiers m j) :
      f ((weakOrderFiberEquiv m k j (s,r)).val) = g r := h s r
  simp only [he, sum_const, nsmul_eq_mul, card_univ, card_tierSubset]

/-- Conditional on a coarse type word with `m` outer positions, an exact
mean over independent uniform tier assignments is an inverse-tier
polynomial. The same canonical reward must be used for every filling. -/
theorem tier_assignment_polynomial (m K : ℕ)
    (f : (k : ℕ) → (Fin m → Fin k) → ℚ) (g : (j : ℕ) → OntoTiers m j → ℚ)
    (h : ∀ k ≤ K, ∀ j (s : TierSubset k j) (r : OntoTiers m j), f k (subsetParam s ∘ r.val) = g j r) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ m-1 ∧ ∀ k : ℕ, 0 < k → k ≤ K →
      P.eval (1/(k:ℚ)) = (∑ x : Fin m → Fin k, f k x) / (k:ℚ)^m := by
  classical
  let S : Finset (Fin (m+1)) := univ.filter (fun j => m = 0 ∨ j.val ≠ 0)
  obtain ⟨P,hP,hPe⟩ := weak_order_mixture_polynomial S m (fun _ => m) Fin.val
    (fun j => ∑ r : OntoTiers m j.val, g j.val r) (by
      intro j hj
      have ht := j.isLt
      have hj' : m = 0 ∨ j.val ≠ 0 := (mem_filter.mp hj).2
      change j.val ≤ m ∧ m ≤ m ∧ (m ≠ 0 → 0 < j.val)
      exact ⟨by omega,le_rfl,by omega⟩)
  refine ⟨P,hP,fun k hk hK => ?_⟩
  rw [hPe k hk]
  let jof (u : Fin m → Fin k) : Fin (m+1) := ⟨(univ.image u).card,by
    have hcard : (univ.image u).card ≤ m := card_image_le.trans_eq (by simp)
    omega⟩
  have hsplit : (∑ x : Fin m → Fin k, f k x) =
      ∑ j : Fin (m+1), (k.choose j.val : ℚ) * ∑ r : OntoTiers m j.val, g j.val r := by
    rw [← (Equiv.sigmaFiberEquiv jof).sum_comp (f k)]
    change (∑ x : Σ j, {u : Fin m → Fin k // jof u = j}, f k x.2.val) = _
    rw [Fintype.sum_sigma (fun x : Σ j, {u : Fin m → Fin k // jof u = j} => f k x.2.val)]
    apply sum_congr rfl
    intro j hj
    let E : {u : Fin m → Fin k // jof u = j} ≃ {u : Fin m → Fin k // (univ.image u).card = j.val} :=
      Equiv.subtypeEquivRight (fun u => ⟨fun he => congrArg Fin.val he,fun he => Fin.ext (show (jof u).val = j.val from he)⟩)
    have he : (∑ x : {u : Fin m → Fin k // jof u = j}, f k x.val) =
        ∑ x : {u : Fin m → Fin k // (univ.image u).card = j.val}, f k x.val :=
      E.sum_comp (fun x : {u : Fin m → Fin k // (univ.image u).card = j.val} => f k x.val)
    exact he.trans (weighted_weak_order_fiber m k j.val _ _ (h k hK j.val))
  rw [hsplit]
  have he (j : Fin (m+1)) (hj : j ∉ S) : (∑ r : OntoTiers m j.val, g j.val r) = 0 := by
    have hh : m ≠ 0 ∧ j.val = 0 := by simpa [S,not_or] using hj
    apply sum_eq_zero
    intro r hr
    have hr' := (r.val ⟨0,Nat.pos_of_ne_zero hh.1⟩).isLt
    omega
  rw [← sum_subset (subset_univ S) (fun j _ hj => by rw [he j hj,mul_zero])]
  rw [div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [div_eq_mul_inv]
  ring

end BFAsymptotic
