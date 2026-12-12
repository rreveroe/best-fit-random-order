import BFAsymptotic.ThresholdVolume
import Mathlib.Data.Finset.Max

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- All indices in this set and all bucket keys are functions of the
block-head state. No chosen survivor occurs in the data. -/
def headBucket (s : State) (t : ℝ) {K : ℕ} (key : Fin s.length → Fin K) (j : Fin K) : Finset (Fin s.length) :=
  Finset.univ.filter (fun i => t ≤ 1-s.get i ∧ key i = j)

private theorem first_hit {s : State} {xs : List ℝ} (j : ℕ) (h : ∃ a : Fin xs.length, blockDest s xs a = j) :
    ∃ a : Fin xs.length, blockDest s xs a = j ∧ ∀ b : Fin xs.length, b < a → blockDest s xs b ≠ j := by
  let S := Finset.univ.filter (fun a : Fin xs.length => blockDest s xs a = j)
  have he : S.Nonempty := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  exact ⟨S.min' he,(Finset.mem_filter.mp (S.min'_mem he)).2,fun b hb hc =>
    (not_le_of_gt hb) (S.min'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))⟩

private theorem first_hit_frame (s : State) (xs : List ℝ) (j : Fin s.length) (a : Fin xs.length)
    (h : ∀ b : Fin xs.length, b < a → blockDest s xs b ≠ j.val) :
    loadAt (blockFrame s xs a.val) j.val = s.get j := by
  rw [block_load_received _ _ _ _ a.isLt.le]
  have hz : received s xs j.val a.val = 0 := by
    unfold received
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun hh => h b hh.1 hh.2)
  simp only [hz,add_zero,loadAt,List.getElem?_eq_getElem j.isLt,Option.getD_some,List.get_eq_getElem]

set_option maxHeartbeats 1000000 in
/-- Once a wide old box is touched only by fillers, every such box except
possibly one either got a first filler above t/2 or is depleted by the
latest small-first touch. The argument uses actual BF destinations. -/
theorem filler_only_wide_count (s : State) (xs : List ℝ) (t : ℝ) (ht : 0 < t)
    (hx : ∀ x ∈ xs, 0 < x) (E : Finset (Fin s.length))
    (hwide : ∀ j ∈ E, t ≤ 1-s.get j)
    (hhit : ∀ j ∈ E, ∃ a : Fin xs.length, blockDest s xs a = j.val)
    (hfill : ∀ j ∈ E, ∀ a : Fin xs.length, blockDest s xs a = j.val → xs.get a ≤ t) :
    (E.card:ℝ) ≤ 1+2*fillerVolume t xs/t := by
  let f (j : ↥E) := Classical.choose (first_hit j.val.val (hhit j.val j.property))
  have H (j : ↥E) := Classical.choose_spec (first_hit j.val.val (hhit j.val j.property))
  have hinj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (Fin.ext ((H i).1.symm.trans ((congrArg (blockDest s xs) h).trans (H j).1)))
  let small := (Finset.univ : Finset ↥E).filter (fun j => xs.get (f j) ≤ t/2)
  have hb (j : ↥E) (hj : ¬j ∈ small) : t/2 < received s xs j.val.val xs.length := by
    have hs : t/2 < xs.get (f j) := lt_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    apply hs.trans_le
    unfold received
    have h := Finset.single_le_sum (f := fun a : Fin xs.length => if a.val < xs.length ∧ blockDest s xs a = j.val.val then xs.get a else 0)
      (fun a _ => by
        change 0 ≤ if a.val < xs.length ∧ blockDest s xs a = j.val.val then xs.get a else 0
        split
        · exact (hx _ (List.get_mem _ _)).le
        · exact le_rfl) (Finset.mem_univ (f j))
    have hh : blockDest s xs (f j) = j.val.val := (H j).1
    simpa only [Fin.isLt,hh,true_and,if_true] using h
  have hlarge (i j : ↥E) (hij : f i < f j) (hj : j ∈ small) : t/2 < received s xs i.val.val xs.length := by
    let a := f i
    let b := f j
    let p := blockFrame s xs a.val
    let q := blockFrame s xs b.val
    have hp := (warm_reach_extends (frame_reach s xs (fun x hx' => (hx x hx').le) (show 0 ≤ a.val from Nat.zero_le _))).1
    have hq := (warm_reach_extends (frame_reach s xs (fun x hx' => (hx x hx').le) (show 0 ≤ b.val from Nat.zero_le _))).1
    change s.length ≤ p.length at hp
    change s.length ≤ q.length at hq
    let i₀ : Fin p.length := i.val.castLE hp
    let j₀ : Fin p.length := j.val.castLE hp
    let i₁ : Fin q.length := i.val.castLE hq
    let j₁ : Fin q.length := j.val.castLE hq
    have hload {z : State} (k : Fin z.length) : loadAt z k.val = z.get k := by
      simp only [loadAt,List.getElem?_eq_getElem k.isLt,Option.getD_some,List.get_eq_getElem]
    have h₀ : p.get i₀ = s.get i.val := (hload i₀).symm.trans (first_hit_frame s xs i.val a (H i).2)
    have h₁ : p.get j₀ = s.get j.val := (hload j₀).symm.trans (first_hit_frame s xs j.val a (fun c hc => (H j).2 c (hc.trans hij)))
    have h₂ : q.get j₁ = s.get j.val := (hload j₁).symm.trans (first_hit_frame s xs j.val b (H j).2)
    have hrec (l : Fin s.length) (c : Fin xs.length) (d : Fin (blockFrame s xs c.val).length) (hd : d.val = l.val) :
        (blockFrame s xs c.val).get d = s.get l+received s xs l.val c.val := by
      rw [← hload d,hd,block_load_received _ _ _ _ c.isLt.le,hload l]
    have hpos : 0 < received s xs i.val.val b.val := by
      unfold received
      have h := Finset.single_le_sum (f := fun c : Fin xs.length => if c.val < b.val ∧ blockDest s xs c = i.val.val then xs.get c else 0)
        (fun c _ => by
          change 0 ≤ if c.val < b.val ∧ blockDest s xs c = i.val.val then xs.get c else 0
          split
          · exact (hx _ (List.get_mem _ _)).le
          · exact le_rfl) (Finset.mem_univ a)
      have ha : xs.get a ≤ _ := (if_pos ⟨hij,(H i).1⟩).symm.le.trans h
      exact (hx _ (List.get_mem _ _)).trans_le ha
    have hgrow : p.get i₀ < q.get i₁ := by
      rw [h₀,hrec _ _ i₁ rfl]
      linarith only [hpos]
    have hit (c : Fin xs.length) (l : Fin s.length) (d : Fin (blockFrame s xs c.val).length)
        (h : blockDest s xs c = l.val) (he : d.val = l.val) : target (blockFrame s xs c.val) (xs.get c) = some d := by
      rcases blockDest_open_or_old s xs c with ⟨_,hh⟩ | ⟨r,hr,hh⟩
      · exact False.elim (Nat.ne_of_lt d.isLt (he.trans (h.symm.trans hh)))
      · rwa [show r = d from Fin.ext (hh.symm.trans (h.trans he.symm))] at hr
    have hi' := earlier_filler_box_depleted p q t (xs.get a) (xs.get b) i₀ j₀ i₁ j₁
      (hfill i.val i.property a (H i).1) (Finset.mem_filter.mp hj).2 (by rw [h₀]; exact hwide i.val i.property)
      (by rw [h₁]; exact hwide j.val j.property) (hit a i.val i₀ (H i).1 rfl) (hit b j.val j₁ (H j).1 rfl) hgrow (h₂.trans h₁.symm)
    rw [hrec _ _ i₁ rfl,h₀,add_sub_cancel_left] at hi'
    exact hi'.trans_le (received_mono s xs (fun x hx' => (hx x hx').le) _ b.isLt.le)
  let C := E.filter (fun j => t/2 < received s xs j.val xs.length)
  have hC : E.card ≤ C.card+1 := by
    let B := E\C
    have hB : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hiE,hiN⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨hjE,hjN⟩ := Finset.mem_sdiff.mp hj
      let i' : ↥E := ⟨i,hiE⟩
      let j' : ↥E := ⟨j,hjE⟩
      have hs (k : ↥E) (hk : k.val ∉ C) : k ∈ small := by
        by_contra hh
        exact hk (Finset.mem_filter.mpr ⟨k.property,hb k hh⟩)
      rcases lt_trichotomy (f i') (f j') with h | h | h
      · exact False.elim (hiN (Finset.mem_filter.mpr ⟨hiE,hlarge i' j' h (hs j' hjN)⟩))
      · exact congrArg Subtype.val (hinj h)
      · exact False.elim (hjN (Finset.mem_filter.mpr ⟨hjE,hlarge j' i' h (hs i' hiN)⟩))
    have he := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun j => t/2 < received s xs j.val xs.length) E)
    change B.card + C.card = E.card at he
    omega
  have hv : (C.card:ℝ)*(t/2) ≤ fillerVolume t xs := by
    let e : Fin s.length ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    have he := received_sum_le_where s xs (fun x hx' => (hx x hx').le) (C.map e) (fun i => xs.get i ≤ t)
      (fun a ha => by
        obtain ⟨j,hj,he⟩ := Finset.mem_map.mp ha
        exact hfill j (Finset.mem_filter.mp hj).1 a he.symm)
    rw [Finset.sum_map] at he
    have hm := Finset.sum_le_sum (s := C) (fun j hj => (Finset.mem_filter.mp hj).2.le)
    simp only [Finset.sum_const,nsmul_eq_mul] at hm
    exact hm.trans he
  have he : (C.card:ℝ) ≤ 2*fillerVolume t xs/t := by
    apply (le_div_iff₀ ht).mpr
    linarith only [hv]
  have hh : (E.card:ℝ) ≤ (C.card:ℝ)+1 := by exact_mod_cast hC
  linarith only [hh,he]

end
end BFAsymptotic
