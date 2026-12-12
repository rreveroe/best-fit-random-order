import BFAsymptotic.ThresholdPathVolume

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section
namespace CoreCalendar
variable (I : Instance) (ρ : Order I)
local notation "τ" => (1/4:ℝ)

abbrev QuarterFiber := CoreFiber I τ ρ

def blockList (h j : ℕ) (π : QuarterFiber I ρ) : List ℝ :=
  (physicalInterval I τ ρ (j*h) ((j+1)*h)).map (I.size ∘ π.val)
def blockState (h j : ℕ) (π : QuarterFiber I ρ) : State :=
  stateAfter I π.val (cut I τ ρ (j*h))

def badLow (h : ℕ) (hp : 0 < h) (δ : ℝ) (π : QuarterFiber I ρ) (j : ℕ) : Prop :=
  ∃ hj : j < fullCount I τ ρ h,
    let W := blockWindow I τ ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I τ ρ hj) π
    ¬ W.high δ (blockState I ρ h j π) ∧
    ∃ k : Fin (blockList I ρ h j π).length,
      FillerInterference (blockFrame (blockState I ρ h j π) (blockList I ρ h j π) k.val) τ ((blockList I ρ h j π).get k)

def badIndices (h : ℕ) (hp : 0 < h) (δ : ℝ) (π : QuarterFiber I ρ) : Finset ℕ :=
  (Finset.range (fullCount I τ ρ h)).filter (badLow I ρ h hp δ π)

def finalCut (h : ℕ) (hp : 0 < h) (δ : ℝ) (π : QuarterFiber I ρ) : ℕ :=
  if H : (badIndices I ρ h hp δ π).Nonempty then (badIndices I ρ h hp δ π).max' H+1 else 0

theorem finalCut_le (h : ℕ) (hp : 0 < h) (δ : ℝ) (π : QuarterFiber I ρ) :
    finalCut I ρ h hp δ π ≤ fullCount I τ ρ h := by
  unfold finalCut
  split
  · apply Nat.succ_le_of_lt
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
  · exact Nat.zero_le _

private theorem after_finalCut (h : ℕ) (hp : 0 < h) (δ : ℝ) (π : QuarterFiber I ρ) (j : ℕ)
    (ha : finalCut I ρ h hp δ π ≤ j) : ¬badLow I ρ h hp δ π j := by
  intro hb
  have hj : j < fullCount I τ ρ h := by obtain ⟨H,_⟩ := hb; exact H
  have hm : j ∈ badIndices I ρ h hp δ π := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hb⟩
  have hne : (badIndices I ρ h hp δ π).Nonempty := ⟨j,hm⟩
  have hl := Finset.le_max' _ j hm
  unfold finalCut at ha
  rw [dif_pos hne] at ha
  omega

private theorem block_replay (h j : ℕ) (π : QuarterFiber I ρ) :
    blockState I ρ h (j+1) π = runFrom (blockState I ρ h j π) (blockList I ρ h j π) :=
  physical_block_replay I τ ρ π _ _ (Nat.mul_le_mul_right h (Nat.le_succ j))

private theorem later_added_eq (h : ℕ) (hp : 0 < h) (δ : ℝ) (π : QuarterFiber I ρ) (j : ℕ)
    (ha : finalCut I ρ h hp δ π ≤ j) (hj : j < fullCount I τ ρ h) :
    ((blockState I ρ h (j+1) π).length:ℝ)-(blockState I ρ h j π).length = fullCost I τ ρ h hp δ j (coreOrder I τ ρ π) := by
  let W := blockWindow I τ ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I τ ρ hj) π
  let s := blockState I ρ h j π
  let w := blockList I ρ h j π
  have he : fullCost I τ ρ h hp δ j (coreOrder I τ ρ π) = W.alternative δ s π.val := by
    rw [fullCost,dif_pos hj]
    exact congrArg (fun p : QuarterFiber I ρ => (blockWindow I τ ρ (j*h) ((j+1)*h)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I τ ρ hj) p).alternative δ (blockState I ρ h j p) p.val)
      ((coreOrder I τ ρ).symm_apply_apply π)
  rw [he,block_replay I ρ h j π]
  have hx : ∀ x ∈ w, 0 ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (I.size_pos _).le
  have hv : s.length ≤ (runFrom s w).length := (warm_reach_extends (reach_run s w hx)).1
  change ((runFrom s w).length:ℝ)-s.length = _
  by_cases hH : W.high δ s
  · simp only [RealBlockWindow.alternative,if_pos hH,physicalAdded]
    exact (Nat.cast_sub hv).symm
  · have hs : ∀ x ∈ s, 0 ≤ x := fun x hx => ((prefix_invariant I π.val _).1 x hx).1.le
    rcases low_block_alternative s τ w (by norm_num) hs hx with hquiet | ⟨k,hk,_⟩
    · have hn := coreWord_filter I τ ρ π (j*h) ((j+1)*h)
      change w.filter (fun x => decide (τ<x)) = (List.ofFn (W.ordinary.orderEmbOfFin rfl)).map (I.size ∘ π.val) at hn
      simp only [RealBlockWindow.alternative,if_neg hH,physicalAdded]
      rw [← hn,← hquiet,Nat.cast_sub hv]
    · exact False.elim ((after_finalCut I ρ h hp δ π j ha) ⟨hj,hH,k,hk⟩)

private theorem run_sum_from (s : State) (w : List ℝ) : (runFrom s w).sum = s.sum+w.sum := by
  induction w generalizing s with
  | nil => simp [runFrom]
  | cons x w ih =>
    change (runFrom (step s x) w).sum = _
    rw [ih,sum_step,List.sum_cons,add_assoc]

private theorem filler_le_volume (t : ℝ) (w : List ℝ) (hw : ∀ x∈w, 0 ≤ x) : (w.filter (fun x => decide (x≤t))).sum ≤ w.sum := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have H := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    by_cases h : x≤t
    · simpa only [List.filter_cons,decide_eq_true h,if_true,List.sum_cons] using add_le_add_left H x
    · simp only [List.filter_cons,decide_eq_false h,Bool.false_eq_true,if_false,List.sum_cons]
      exact H.trans (le_add_of_nonneg_left (hw x (by simp)))

/-- The stopping block pays whole-block new volume once, regardless of
where the particular interfering arrival lies in that block. -/
private theorem cutoff_prefix_charge (h : ℕ) (hp : 0 < h) (δ : ℝ) (hd : 0 < δ) (π : QuarterFiber I ρ)
    (hV : volume I/(N I τ ρ:ℝ) ≤ 1) :
    let b := finalCut I ρ h hp δ π
    let Z := volPeak I τ ρ π
    (blockState I ρ h b π).length ≤ (4/3:ℝ)*(volume I/(N I τ ρ:ℝ)*((b*h:ℕ):ℝ)+Z)+
      (1+1/δ)*((9:ℝ)*h+3+16*Z)+1+2*((h:ℝ)+2*Z) := by
  dsimp only
  let Z := volPeak I τ ρ π
  let b := finalCut I ρ h hp δ π
  have hZ := volPeak_nonneg I τ ρ π
  by_cases he : (badIndices I ρ h hp δ π).Nonempty
  · let j := (badIndices I ρ h hp δ π).max' he
    have hjB : j ∈ badIndices I ρ h hp δ π := Finset.max'_mem _ _
    have heq : b = j+1 := dif_pos he
    obtain ⟨hj,hL,k,hk⟩ := (Finset.mem_filter.mp hjB).2
    let W := blockWindow I τ ρ (j*h) ((j+1)*h) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp) (full_end I τ ρ hj) π
    let s := blockState I ρ h j π
    let w := blockList I ρ h j π
    have hw : ∀ x∈w, 0 ≤ x := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact (I.size_pos _).le
    have hs : ∀ x∈s, 0 ≤ x := fun x hx => ((prefix_invariant I π.val _).1 x hx).1.le
    have hlow := interfering_low_block_volume s τ w (by norm_num) hs hw k hk
    have hsum : (blockFrame s w k.val).sum ≤ (runFrom s w).sum := by
      unfold blockFrame
      rw [run_sum_from,run_sum_from]
      conv_rhs => rw [← List.take_append_drop k.val w,List.sum_append]
      have hh : 0 ≤ (w.drop k.val).sum := List.sum_nonneg (fun x hx => hw x ((List.drop_sublist _ _).subset hx))
      linarith only [hh]
    have hW : (wideAtHead s τ).card ≤ (1+⌊1/δ⌋₊)*W.cutoffBudget := Nat.le_of_not_gt hL
    have hvol : w.sum ≤ (h:ℝ)+2*Z := by
      have hv' := interval_volume_bound I τ ρ π (j*h) ((j+1)*h) (Nat.mul_le_mul_right h (Nat.le_succ j)) (full_end I τ ρ hj)
      have h' : (j+1)*h-j*h=h := by rw [Nat.add_mul,one_mul]; omega
      rw [h'] at hv'
      have hf := mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg (α:=ℝ) h)
      change w.sum ≤ _ at hv'
      linarith only [hv',hf]
    have hfill : (W.filler π.val).sum ≤ w.sum := by
      have H : w.filter (fun x => decide (x≤τ)) = W.filler π.val := by
        dsimp only [w,blockList,RealBlockWindow.filler,W,blockWindow]
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro i hi
        have h : I.size (π.val i) ≤ τ ↔ i ∉ intervalSites I τ ρ (j*h) ((j+1)*h) := by
          rw [mem_intervalSites,not_and,← core_type_fixed I τ ρ π i]
          exact ⟨fun ha h' => (not_lt_of_ge ha h').elim,fun ha => le_of_not_gt (fun h' => ha h' hi)⟩
        by_cases hx : I.size (π.val i) ≤ τ
        · exact (decide_eq_true hx).trans (decide_eq_true (h.mp hx)).symm
        · exact (decide_eq_false hx).trans (decide_eq_false (fun e => hx (h.mpr e))).symm
      rw [← H]
      exact filler_le_volume τ w hw
    have hQ : (W.cutoffBudget:ℝ) ≤ (9:ℝ)*h+3+16*Z := by
      have hf : 0 ≤ (W.filler π.val).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact (I.size_pos _).le
      have hceil : ((⌈2*(W.filler π.val).sum/τ⌉₊:ℕ):ℝ) ≤ 2*(W.filler π.val).sum/τ+1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hc : W.ordinary.card = h := by
        change (intervalSites I τ ρ (j*h) ((j+1)*h)).card = h
        rw [intervalSites,Finset.card_map,interval_card I τ ρ (Nat.mul_le_mul_right h (Nat.le_succ j)) (full_end I τ ρ hj),Nat.succ_mul]
        omega
      unfold RealBlockWindow.cutoffBudget
      rw [hc]
      push_cast
      linarith only [hfill,hvol,hceil]
    have hK : ((1+⌊1/δ⌋₊:ℕ):ℝ) ≤ 1+1/δ := by push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _
    have hWide : ((wideAtHead s τ).card:ℝ) ≤ (1+1/δ)*((9:ℝ)*h+3+16*Z) :=
      (by exact_mod_cast hW : _ ≤ ((1+⌊1/δ⌋₊:ℕ):ℝ)*(W.cutoffBudget:ℝ)).trans
        (mul_le_mul hK hQ (Nat.cast_nonneg _) (by positivity))
    have hVpref := (abs_le.mp (head_volume_error I τ ρ π ((j+1)*h) (full_end I τ ρ hj))).2
    rw [← block_replay I ρ h j π] at hlow hsum
    change (blockState I ρ h (j+1) π).sum-volume I/(N I τ ρ:ℝ)*(((j+1)*h:ℕ):ℝ) ≤ Z at hVpref
    change ((blockState I ρ h b π).length:ℝ) ≤ (4/3:ℝ)*(volume I/(N I τ ρ:ℝ)*((b*h:ℕ):ℝ)+Z)+
      (1+1/δ)*(9*(h:ℝ)+3+16*Z)+1+2*((h:ℝ)+2*Z)
    rw [heq]
    have H : (blockFrame s w k.val).sum/(1-τ) = (4/3:ℝ)*(blockFrame s w k.val).sum := by ring
    rw [H] at hlow
    linarith only [hlow,hsum,hVpref,hWide,hvol]
  · have hb0 : b = 0 := dif_neg he
    change ((blockState I ρ h b π).length:ℝ) ≤ _
    rw [hb0]
    have hzero : blockState I ρ h 0 π = [] := by simp [blockState,cut,stateAfter,runFrom]
    rw [hzero]
    simp only [List.length_nil,Nat.cast_zero]
    have hz : 0 ≤ volume I := Finset.sum_nonneg (fun i _ => (I.size_pos i).le)
    positivity

private theorem interval_delta (f : ℕ → ℝ) (n b : ℕ) (hb : b ≤ n) :
    (∑ j ∈ (Finset.range n).filter (fun j => b≤j), (f (j+1)-f j)) = f n-f b := by
  have h (k : ℕ) : (∑ j ∈ Finset.range k, (f (j+1)-f j)) = f k-f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have hs := Finset.sum_filter_add_sum_filter_not (s := Finset.range n) (p := fun j => j < b) (f := fun j => f (j+1)-f j)
  have he : (Finset.range n).filter (fun j => j<b)=Finset.range b := by ext j; simp only [Finset.mem_filter,Finset.mem_range]; omega
  rw [he,h b,h n] at hs
  simp only [not_lt] at hs
  linarith only [hs]

/-- U5 pathwise assembly, prior to taking any conditional mean. The
prefix and suffix share a single realized cut, with no repeated charge
for an initial stock or one of its boxes. -/
theorem complement_path (h : ℕ) (hp : 0 < h) (δ : ℝ) (hd : 0 < δ) (π : QuarterFiber I ρ)
    (hn : 0 < N I τ ρ) (hV : volume I/(N I τ ρ:ℝ) ≤ 1) :
    let b := finalCut I ρ h hp δ π
    let Z := volPeak I τ ρ π
    (bins I π.val:ℝ) ≤ (4/3:ℝ)*(volume I/(N I τ ρ:ℝ)*((b*h:ℕ):ℝ))+
      suffixSum (fullCost I τ ρ h hp δ) (fullCount I τ ρ h) b (coreOrder I τ ρ π)+
      (1+1/δ)*((9:ℝ)*h+3+16*Z)+2+4*(h:ℝ)+(28/3:ℝ)*Z := by
  dsimp only
  let b := finalCut I ρ h hp δ π
  let q := fullCount I τ ρ h
  let f (j : ℕ) := ((blockState I ρ h j π).length:ℝ)
  have hb : b≤q := finalCut_le I ρ h hp δ π
  have htail : q*h ≤ N I τ ρ := Nat.div_mul_le_self _ _
  let w := ((physicalInterval I τ ρ (q*h) (N I τ ρ)).map (I.size ∘ π.val))
  have hrun : bins I π.val = (runFrom (blockState I ρ h q π) w).length := by
    have H := physical_block_replay I τ ρ π (q*h) (N I τ ρ) htail
    have hcut : cut I τ ρ (N I τ ρ) = I.n := by
      simp only [cut,if_neg hn.ne',dif_neg (Nat.lt_irrefl _)]
    rw [hcut] at H
    exact congrArg List.length H
  have hv0 : ∀ x∈w, 0 ≤ x := fun x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact (I.size_pos _).le
  have hv := block_new_volume (blockState I ρ h q π) w hv0
  have hs := (warm_reach_extends (reach_run (blockState I ρ h q π) w hv0)).1
  rw [Nat.cast_sub hs,← hrun] at hv
  have hmod : (N I τ ρ)-q*h < h := by
    have he := Nat.mod_add_div (N I τ ρ) h
    have hf := Nat.mod_lt (N I τ ρ) hp
    change (N I τ ρ)%h+h*q=N I τ ρ at he
    rw [Nat.mul_comm h q] at he
    omega
  have hvol := interval_volume_bound I τ ρ π (q*h) (N I τ ρ) htail le_rfl
  have hnV : 0 ≤ volume I/(N I τ ρ:ℝ) := div_nonneg (Finset.sum_nonneg (fun i _ => (I.size_pos i).le)) (by positivity)
  have hmV := (mul_le_mul_of_nonneg_left (show (((N I τ ρ)-q*h:ℕ):ℝ) ≤ h by exact_mod_cast hmod.le) hnV).trans
    (mul_le_mul_of_nonneg_right hV (by positivity : 0 ≤ (h:ℝ)))
  change w.sum ≤ _ at hvol
  have hdlt : suffixSum (fullCost I τ ρ h hp δ) q b (coreOrder I τ ρ π) = f q-f b := by
    unfold suffixSum
    rw [← interval_delta f q b hb]
    exact Finset.sum_congr rfl (fun j hj => (later_added_eq I ρ h hp δ π j (Finset.mem_filter.mp hj).2 (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).symm)
  have hpre := cutoff_prefix_charge I ρ h hp δ hd π hV
  dsimp only at hpre
  change f b ≤ _ at hpre
  change _-f q ≤ _ at hv
  rw [hdlt]
  linarith only [hpre,hvol,hmV,hv]

end CoreCalendar
end
end BFAsymptotic
