import BFAsymptotic.ThresholdVolume

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

def wideAtHead (s : State) (t : ℝ) : Finset (Fin s.length) := Finset.univ.filter (fun j => t ≤ 1-s.get j)

def FillerInterference (s : State) (t x : ℝ) : Prop :=
  x ≤ t ∧ (target s x = none ∨ ∃ j, target s x = some j ∧ t ≤ 1-s.get j)

private theorem quiet_of_no_interference (s : State) (t : ℝ) (xs : List ℝ)
    (hx : ∀ x ∈ xs, 0 ≤ x) (hn : ∀ k : Fin xs.length, ¬ FillerInterference (blockFrame s xs k.val) t (xs.get k)) :
    QuietFillerBlock t s xs := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons x xs ih =>
    refine .cons s x xs (hx x (by simp)) ?_ (ih (step s x) (fun y hy => hx y (List.mem_cons_of_mem _ hy)) ?_)
    · intro h
      have hn0 := hn (⟨0,by simp⟩ : Fin (x::xs).length)
      change ¬ FillerInterference s t x at hn0
      cases ht : target s x with
      | none => exact False.elim (hn0 ⟨h,Or.inl ht⟩)
      | some j => exact ⟨j,rfl,lt_of_not_ge (fun hj => hn0 ⟨h,Or.inr ⟨j,ht,hj⟩⟩)⟩
    · intro k
      exact hn k.succ

private theorem frame_load_nonneg (s : State) (xs : List ℝ) (hS : ∀ x ∈ s, 0 ≤ x)
    (hx : ∀ x ∈ xs, 0 ≤ x) (k : ℕ) (hk : k ≤ xs.length) (j : Fin (blockFrame s xs k).length) :
    0 ≤ (blockFrame s xs k).get j := by
  have he : loadAt (blockFrame s xs k) j.val = (blockFrame s xs k).get j := by
    simp only [loadAt,List.getElem?_eq_getElem j.isLt,Option.getD_some,List.get_eq_getElem]
  rw [← he,block_load_received _ _ _ _ hk]
  apply add_nonneg _ (received_nonneg s xs hx _ _)
  by_cases h : j.val < s.length
  · simpa only [loadAt,List.getElem?_eq_getElem h,Option.getD_some] using hS _ (List.getElem_mem h)
  · simp [loadAt,List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem interfering_low_block_volume (s : State) (t : ℝ) (xs : List ℝ)
    (ht : t < 1) (hs : ∀ x ∈ s, 0 ≤ x) (hx : ∀ x ∈ xs, 0 ≤ x)
    (k : Fin xs.length) (hi : FillerInterference (blockFrame s xs k.val) t (xs.get k)) :
    ((runFrom s xs).length:ℝ) ≤ (blockFrame s xs k.val).sum/(1-t)+(wideAtHead s t).card+1+2*xs.sum := by
  let z := blockFrame s xs k.val
  have hR : WarmReach s z := reach_run s (xs.take k.val) (fun a ha => hx a ((List.take_sublist _ _).subset ha))
  obtain ⟨hlen,hmono⟩ := warm_reach_extends hR
  let W := wideAtHead s t
  let N := (Finset.univ : Finset (Fin s.length)).filter (fun i => ¬ t ≤ 1-s.get i)
  let e : Fin s.length ↪ Fin z.length := ⟨Fin.castLE hlen,fun _ _ h => Fin.ext (congrArg (fun i : Fin z.length => i.val) h)⟩
  have hN (i : Fin s.length) (hi' : i ∈ N) : 1-t ≤ z.get (e i) := by
    have hnar : 1-z.get (e i) < t := by
      have h := hmono i
      have hn := lt_of_not_ge (Finset.mem_filter.mp hi').2
      change s.get i ≤ z.get (e i) at h
      linarith only [h,hn]
    have hr := interfering_filler_refused_by_narrow z t (xs.get k) hi.2 (e i) hnar
    linarith only [hr,hi.1]
  have hbound : (N.card:ℝ)*(1-t) ≤ z.sum := by
    calc
      _ = ∑ i ∈ N, (1-t) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ N, z.get (e i) := Finset.sum_le_sum hN
      _ = ∑ i ∈ N.map e, z.get i := (Finset.sum_map ..).symm
      _ ≤ ∑ i : Fin z.length, z.get i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => frame_load_nonneg s xs hs hx k.val k.isLt.le j)
      _ = z.sum := by
        conv_rhs => rw [← List.ofFn_getElem z,List.sum_ofFn]
        rfl
  have hn : (N.card:ℝ) ≤ z.sum/(1-t) := (le_div_iff₀ (sub_pos.mpr ht)).2 hbound
  have hw : W.card+N.card = s.length := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin s.length))) (fun i => t ≤ 1-s.get i)
    simpa only [W,wideAtHead,N,Finset.card_univ,Fintype.card_fin] using h
  have hw' : (W.card:ℝ)+(N.card:ℝ) = (s.length:ℝ) := by exact_mod_cast hw
  have hb := block_new_volume s xs hx
  have hlen' := (warm_reach_extends (reach_run s xs hx)).1
  rw [Nat.cast_sub hlen'] at hb
  linarith only [hb,hw',hn]

/-- U3-L. A threshold block is either exactly reproduced (for opening
cost) by the warm core replay, or its terminal total is bounded by one
volume baseline and one charge for new boxes over the whole block. -/
theorem low_block_alternative (s : State) (t : ℝ) (xs : List ℝ)
    (ht : t < 1) (hs : ∀ x ∈ s, 0 ≤ x) (hx : ∀ x ∈ xs, 0 ≤ x) :
    ((runFrom s xs).length = (runFrom s (xs.filter (fun x => decide (t < x)))).length) ∨
    ∃ k : Fin xs.length, FillerInterference (blockFrame s xs k.val) t (xs.get k) ∧
      ((runFrom s xs).length:ℝ) ≤ (blockFrame s xs k.val).sum/(1-t)+(wideAtHead s t).card+1+2*xs.sum := by
  by_cases he : ∃ k : Fin xs.length, FillerInterference (blockFrame s xs k.val) t (xs.get k)
  · obtain ⟨k,hk⟩ := he
    exact Or.inr ⟨k,hk,interfering_low_block_volume s t xs ht hs hx k hk⟩
  · have hh := quiet_filler_block_replay t (quiet_of_no_interference s t xs hx (fun k hk => he ⟨k,hk⟩)) s rfl
    dsimp only at hh
    exact Or.inl (Nat.add_right_cancel hh.2)

end
end BFAsymptotic
