import BFAsymptotic.ThresholdCalendarEncoding

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- Enumerate a finite subset of positions in its original, increasing
order. This is not the arbitrary enumeration used to index label laws. -/
theorem ordered_finRange {n : ℕ} (S : Finset (Fin n)) :
    List.ofFn (S.orderEmbOfFin rfl) = (List.finRange n).filter (fun i => decide (i ∈ S)) := by
  have hh : List.ofFn (S.orderEmbOfFin rfl) = S.sort (· ≤ ·) := by
    simpa only [List.finRange,List.map_ofFn,Function.comp_def] using S.listMap_orderEmbOfFin_finRange rfl
  rw [hh]
  have hp : (S.sort (· ≤ ·)).Perm ((List.finRange n).filter (fun i => decide (i ∈ S))) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((List.nodup_finRange n).filter _)).2
    intro i
    simp
  have hs := Finset.sort_sorted (· ≤ ·) S
  have ht : ((List.finRange n).filter (fun i => decide (i ∈ S))).Pairwise (· ≤ ·) :=
    (((List.pairwise_lt_finRange n).imp (fun h => LT.lt.le h)).filter _)
  exact List.eq_of_perm_of_sorted hp hs ht

/-- The sequence of ordinary row values is the only input to the
sequential expansion. Values at middle rows must agree with the frozen
sizes recorded in the rows, independently of the relative permutation. -/
private theorem expand_values (rows : BandRows) (v : Fin rows.length → ℝ)
    (hv : ∀ i x, (rows.get i).2 = some x → v i = x) :
    expandBand rows (List.ofFn (fun j => v ((normalRows rows).orderEmbOfFin rfl j))) =
      (List.ofFn (fun i : Fin rows.length => (rows.get i).1 ++ [v i])).flatten := by
  have hh : List.ofFn (fun j => v ((normalRows rows).orderEmbOfFin rfl j)) =
      ((List.finRange rows.length).filter (fun i => (rows.get i).2.isNone)).map v := by
    change List.ofFn (v ∘ (normalRows rows).orderEmbOfFin rfl) = _
    rw [← List.map_ofFn,ordered_finRange]
    congr 1
    apply List.filter_congr
    intro i _
    simp only [normalRows,Finset.mem_filter,Finset.mem_univ,true_and]
    cases (rows.get i).2 <;> rfl
  rw [hh]
  clear hh
  induction rows with
  | nil => simp [expandBand]
  | cons r rs ih =>
    obtain ⟨g,o⟩ := r
    change (Fin (rs.length+1) → ℝ) at v
    have he : ((List.finRange ((g,o)::rs).length).filter (fun i => (((g,o)::rs).get i).2.isNone)).map v =
        (if o.isNone then [v 0] else []) ++ ((List.finRange rs.length).filter (fun i => (rs.get i).2.isNone)).map (Fin.tail v) := by
      simp only [List.length_cons]
      rw [List.finRange_succ]
      simp only [List.filter_cons,List.filter_map,Function.comp_def,Fin.tail_def,List.get_cons_zero]
      split <;> simp
    rw [he,List.ofFn_succ]
    simp only [List.flatten_cons,List.get_cons_zero]
    have hvt (i : Fin rs.length) (x : ℝ) (h : (rs.get i).2 = some x) : Fin.tail v i = x := hv i.succ x h
    cases o with
    | none =>
      simp only [Option.isNone_none,if_true,List.singleton_append,expandBand,List.head?_cons,Option.getD_some,List.tail_cons]
      rw [ih (Fin.tail v) hvt]
      rfl
    | some x =>
      simp only [Option.isNone_some,Bool.false_eq_true,if_false,List.nil_append,expandBand]
      rw [ih (Fin.tail v) hvt,hv (0 : Fin (rs.length+1)) x rfl]
      rfl

private theorem row_item (rows : BandRows) (v : Fin rows.length → ℝ)
    (size : Fin (normalRows rows).card → ℝ) (π : Equiv.Perm (Fin (normalRows rows).card))
    (ho : ∀ j, v ((normalRows rows).orderEmbOfFin rfl j) = size (π j))
    (hm : ∀ i x, (rows.get i).2 = some x → v i = x) (j : Fin ((normalRows rows).card+(middleRows rows).card)) :
    (calendarOfRows rows).physicalItem size π j = v (Fin.cast (rowCount rows) j) := by
  let D := calendarOfRows rows
  obtain ⟨a,rfl⟩ := D.slots.surjective j
  unfold BandCalendar.physicalItem
  rw [Equiv.symm_apply_apply]
  cases a with
  | inl a => exact (ho a).symm
  | inr a =>
    let i := (middleRows rows).orderIsoOfFin rfl a
    have hb : i.val ∉ normalRows rows := Finset.mem_compl.mp i.property
    have he : (rows.get i.val).2 ≠ none := by
      intro H
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [H]; rfl⟩)
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp he
    change ((rows.get i.val).2).getD 0 = v i.val
    rw [hx,Option.getD_some,hm _ _ hx]

/-- Fill ordinary rows in their increasing order, with a pathwise
identity including the effect of every gap in the parsed rows. -/
theorem calendarOfRows_emit (rows : BandRows) (size : Fin (normalRows rows).card → ℝ)
    (π : Equiv.Perm (Fin (normalRows rows).card)) :
    (calendarOfRows rows).expanded size π ((normalRows rows).card+(middleRows rows).card) =
      expandBand rows (List.ofFn (fun j => size (π j))) := by
  let D := calendarOfRows rows
  let e := finCongr (rowCount rows)
  let v (i : Fin rows.length) := D.physicalItem size π (e.symm i)
  have he (j : Fin (normalRows rows).card) : v ((normalRows rows).orderEmbOfFin rfl j) = size (π j) := by
    dsimp only [v]
    have hh : e.symm ((normalRows rows).orderEmbOfFin rfl j) = D.slots (.inl j) := rfl
    rw [hh,BandCalendar.physicalItem,Equiv.symm_apply_apply]
    rfl
  have hf (i : Fin rows.length) (x : ℝ) (hx : (rows.get i).2 = some x) : v i = x := by
    have hi : i ∈ middleRows rows := by
      apply Finset.mem_compl.mpr
      intro H
      have H' := (Finset.mem_filter.mp H).2
      rw [hx] at H'
      cases H'
    let a := ((middleRows rows).orderIsoOfFin rfl).symm ⟨i,hi⟩
    have ha : ((middleRows rows).orderIsoOfFin rfl a).val = i := congrArg Subtype.val (Equiv.apply_symm_apply ((middleRows rows).orderIsoOfFin rfl).toEquiv ⟨i,hi⟩)
    have hh : e.symm i = D.slots (.inr a) := Fin.ext (congrArg (fun k : Fin rows.length => k.val) ha.symm)
    dsimp only [v]
    rw [hh,BandCalendar.physicalItem,Equiv.symm_apply_apply]
    change ((rows.get (((middleRows rows).orderIsoOfFin rfl a).val)).2).getD 0 = x
    rw [ha,hx,Option.getD_some]
  rw [calendarOfRows_expanded]
  have hl : (List.ofFn (fun j : Fin ((normalRows rows).card+(middleRows rows).card) =>
      D.gaps j ++ [D.physicalItem size π j])).length = (normalRows rows).card+(middleRows rows).card := List.length_ofFn
  rw [List.take_of_length_le hl.le]
  have hx := expand_values rows v hf
  simp only [he] at hx
  rw [hx]
  congr 1
  apply List.ext_getElem (by simp [rowCount])
  intro i hi hi'
  simp only [List.getElem_ofFn]
  change (rows.get ⟨i,by simpa only [List.length_ofFn] using hi'⟩).1 ++
    [D.physicalItem size π ⟨i,by simpa only [List.length_ofFn] using hi⟩] = _
  rfl

end
end BFAsymptotic
