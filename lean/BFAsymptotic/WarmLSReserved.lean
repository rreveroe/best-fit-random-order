import BFAsymptotic.WarmLSLabels
import BFAsymptotic.WarmRankDeviation

namespace BFAsymptotic.WarmSampling
open BFShared
open scoped Classical

noncomputable section

/-- The fixed LS rows of a legal offline packing. These may be its entire
LS set. They are not required to arrive in the row order. -/
structure ReservedRows (I : Instance) (a : ℕ) where
  big : Fin a ↪ Label I
  small : Fin a ↪ Label I
  separated : ∀ i j, big i ≠ small j
  pairFits : ∀ i, I.size (big i)+I.size (small i) ≤ 1

variable {I : Instance} {a : ℕ}

private def rankIndex (a q : ℕ) (block : Fin (a/q)) (pos : Fin q) : Fin a :=
  ⟨block.val*q+pos.val,by
    have h₁ : block.val*q+pos.val < (block.val+1)*q := by rw [Nat.add_mul,one_mul]; omega
    exact h₁.trans_le ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt block.isLt)).trans (Nat.div_mul_le_self _ _))⟩

private theorem rankIndex_lt {a q : ℕ} {i j : Fin (a/q)} (h : i < j) (u v : Fin q) :
    rankIndex a q i u < rankIndex a q j v := by
  change i.val*q+u.val < j.val*q+v.val
  have h₁ : i.val*q+u.val < (i.val+1)*q := by rw [Nat.add_mul,one_mul]; omega
  exact h₁.trans_le ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)).trans (Nat.le_add_right _ _))

private theorem rankIndex_eq_group {a q : ℕ} {i j : Fin (a/q)} {u v : Fin q}
    (h : rankIndex a q i u = rankIndex a q j v) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact (ne_of_lt (rankIndex_lt h' u v)) h
  · exact (ne_of_lt (rankIndex_lt h' v u)) h.symm

private def rankRowEmb (a q : ℕ) (i : Fin (a/q)) : Fin q ↪ Fin a :=
  ⟨rankIndex a q i,fun u v h => Fin.ext (by have he := congrArg Fin.val h; change i.val*q+u.val = i.val*q+v.val at he; omega)⟩

private def supplyGroup (W : ReservedRows I a) (q : ℕ) (i : Fin (a/q)) : Finset (Label I) :=
  Finset.univ.map ((rankRowEmb a q i).trans W.big)
private def demandGroup (W : ReservedRows I a) (q : ℕ) (i : Fin (a/q)) : Finset (Label I) :=
  Finset.univ.map ((rankRowEmb a q i).trans W.small)

private def groupPrev (a q : ℕ) (j : Fin (a/q-1)) : Fin (a/q) := ⟨j.val,by have := j.isLt; omega⟩
private def groupNext (a q : ℕ) (j : Fin (a/q-1)) : Fin (a/q) := ⟨j.val+1,by have := j.isLt; omega⟩

private def rankInterface (W : ReservedRows I a) (hW : Antitone (fun j => 1-I.size (W.big j)))
    (q : ℕ) (j : Fin (a/q-1)) : LSInterface I q where
  supply := supplyGroup W q (groupPrev a q j)
  demand := demandGroup W q (groupNext a q j)
  disjoint := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hy
    exact W.separated _ _ (hu.trans hv.symm)
  supplyCard := by simp [supplyGroup]
  demandCard := by simp [demandGroup]
  fits := by
    intro x hx y hy
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hy
    change W.big (rankIndex a q (groupPrev a q j) u) = x at hu
    change W.small (rankIndex a q (groupNext a q j) v) = y at hv
    have hlt : groupPrev a q j < groupNext a q j := Nat.lt_succ_self _
    have hle := (rankIndex_lt hlt u v).le
    have hroom := hW hle
    have hfit := W.pairFits (rankIndex a q (groupNext a q j) v)
    rw [← hu,← hv]
    linarith only [hfit,hroom]

private theorem supply_groups_disjoint (W : ReservedRows I a) (q : ℕ) (i j : Fin (a/q))
    (x : Label I) (hi : x ∈ supplyGroup W q i) (hj : x ∈ supplyGroup W q j) : i = j := by
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hi
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hj
  exact rankIndex_eq_group (W.big.injective (hu.trans hv.symm))

private theorem demand_groups_disjoint (W : ReservedRows I a) (q : ℕ) (i j : Fin (a/q))
    (x : Label I) (hi : x ∈ demandGroup W q i) (hj : x ∈ demandGroup W q j) : i = j := by
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hi
  obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hj
  exact rankIndex_eq_group (W.small.injective (hu.trans hv.symm))

private theorem mean_sub' {X : Type*} [Fintype X] (f g : X → ℝ) :
    mean (fun w => f w-g w) = mean f-mean g := by simp only [mean,Finset.sum_sub_distrib,sub_div]

private theorem mean_fin_sum {X J : Type*} [Fintype X] [Fintype J] (f : J → X → ℝ) :
    mean (fun w => ∑ j, f j w) = ∑ j, mean (f j) := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Independent end-to-end LS lower estimate on actual uniform labels.
The witness for each order reassigns labels only across consecutive
rank groups, with no reused supply or reserved request. -/
theorem reserved_LS_mean (I : Instance) (a : ℕ) (W : ReservedRows I a) :
    ∃ X : Order I → ℕ,
      (∀ π, ∃ s d : Fin (X π) ↪ Label I, ∀ j,
        (∃ l : Fin a, W.big l = s j) ∧ (∃ l : Fin a, W.small l = d j) ∧
        π.symm (s j) < π.symm (d j) ∧ I.size (s j)+I.size (d j) ≤ 1) ∧
      (a:ℝ)-mean (fun π : Order I => (X π:ℝ)) ≤ 20*(1+(a:ℝ)^(2/3:ℝ)) := by
  obtain ⟨e,he⟩ := exists_rank_sort a (fun j => I.size (W.big j))
  let W' : ReservedRows I a := ⟨e.toEmbedding.trans W.big,e.toEmbedding.trans W.small,
    fun i j => W.separated (e i) (e j),fun i => W.pairFits (e i)⟩
  have hW : Antitone (fun i => 1-I.size (W'.big i)) := by
    intro i j hij
    exact sub_le_sub_left (he hij) 1
  obtain ⟨q,hq,hscale⟩ := rankGroup_width_bound a
  let G (j : Fin (a/q-1)) := rankInterface W' hW q j
  let X (π : Order I) := ∑ j, (G j).compare π
  refine ⟨X,?_,?_⟩
  · intro π
    have hgrp (j : Fin (a/q-1)) := (G j).realized π
    choose s d h using hgrp
    let T := Σ j : Fin (a/q-1), Fin ((G j).compare π)
    let sf (x : T) : Label I := s x.1 x.2
    let df (x : T) : Label I := d x.1 x.2
    have hsf : Function.Injective sf := by
      rintro ⟨i,x⟩ ⟨j,y⟩ hs
      have hs' : s i x = s j y := hs
      have hj : groupPrev a q i = groupPrev a q j :=
        supply_groups_disjoint W' q _ _ _ (h i x).1 (hs'.symm ▸ (h j y).1)
      have heq : i = j := Fin.ext (congrArg (fun z : Fin (a/q) => z.val) hj)
      subst j
      exact congrArg (Sigma.mk i) ((s i).injective hs')
    have hdf : Function.Injective df := by
      rintro ⟨i,x⟩ ⟨j,y⟩ hd
      have hd' : d i x = d j y := hd
      have hj : groupNext a q i = groupNext a q j :=
        demand_groups_disjoint W' q _ _ _ (h i x).2.1 (hd'.symm ▸ (h j y).2.1)
      have hb : i.val+1 = j.val+1 := congrArg (fun z : Fin (a/q) => z.val) hj
      have heq : i = j := Fin.ext (by omega)
      subst j
      exact congrArg (Sigma.mk i) ((d i).injective hd')
    have hcard : Fintype.card T = X π := by simp [T,X,Fintype.card_sigma]
    let c : Fin (X π) ≃ T := (finCongr hcard.symm).trans (Fintype.equivFin T).symm
    refine ⟨c.toEmbedding.trans ⟨sf,hsf⟩,c.toEmbedding.trans ⟨df,hdf⟩,?_⟩
    intro j
    let t := c j
    obtain ⟨hS,hD,hclock,hfit⟩ := h t.1 t.2
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp hS
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hD
    exact ⟨⟨_,hu⟩,⟨_,hv⟩,hclock,hfit⟩
  · have hg := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (a/q-1)) _ => (G j).mean_deficit)
    rw [← mean_fin_sum] at hg
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
    rw [mean_sub',mean_const] at hg
    have hm : mean (fun π : Order I => ∑ j, ((G j).compare π:ℝ)) = mean (fun π : Order I => (X π:ℝ)) := by
      congr 1
      funext π
      simp [X,Nat.cast_sum]
    rw [hm] at hg
    linarith only [hg,hscale]

end
end BFAsymptotic.WarmSampling
