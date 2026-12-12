import BFAsymptotic.ThresholdPhysicalTokens
import BFAsymptotic.ThresholdReindexedBudget

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- In increasing physical positions, the arbitrary indexing of a
uniform relative permutation is conjugated to chronological indexing. -/
def chronologicalFrozen {n m : ℕ} (Q : Finset (Fin n)) (h : Q.card = m) (ρ : Equiv.Perm (Fin n)) :
    FrozenOutside Q ρ ≃ Equiv.Perm (Fin m) :=
  let e := (Q.orderIsoOfFin h).toEquiv.trans Q.equivFin
  (frozen_order_fin Q ρ).trans (Equiv.permCongr e.symm)

def chronologicalStock {n m : ℕ} (Q : Finset (Fin n)) (h : Q.card = m) (ρ : Equiv.Perm (Fin n)) : Fin m ↪ Fin n :=
  (Q.orderEmbOfFin h).toEmbedding.trans ρ.toEmbedding

theorem chronological_label_eq {n m : ℕ} (Q : Finset (Fin n)) (h : Q.card = m) (ρ : Equiv.Perm (Fin n))
    (π : FrozenOutside Q ρ) (i : Fin m) :
    chronologicalStock Q h ρ (chronologicalFrozen Q h ρ π i) = π.val (Q.orderEmbOfFin h i) := by
  let e := (Q.orderIsoOfFin h).toEquiv.trans Q.equivFin
  have H := uniformOutside_witness Q ρ π (e i)
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply] at H
  unfold chronologicalStock chronologicalFrozen
  change ρ (((Q.orderIsoOfFin h).toEquiv
    (e.symm (frozen_order_fin Q ρ π (e i)))).val) = _
  have hh (j : Fin Q.card) : (Q.orderIsoOfFin h).toEquiv (e.symm j) = Q.equivFin.symm j := by
    change (Q.orderIsoOfFin h).toEquiv ((Q.orderIsoOfFin h).toEquiv.symm (Q.equivFin.symm j)) = _
    exact Equiv.apply_symm_apply _ _
  rw [hh]
  exact H.symm

private theorem chronological_sizes {n m : ℕ} (Q : Finset (Fin n)) (hc : Q.card = m) (ρ : Equiv.Perm (Fin n))
    (π : FrozenOutside Q ρ) (size : Fin n → ℝ) :
    List.ofFn (fun j => size (chronologicalStock Q hc ρ (chronologicalFrozen Q hc ρ π j))) =
      (List.ofFn (Q.orderEmbOfFin rfl)).map (size ∘ π.val) := by
  cases hc
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact congrArg size (chronological_label_eq Q rfl ρ π i)

/-- U4-S pathwise word identity. Given any deterministic increasing
physical position interval containing the free positions Q, the true
label word on its fixed-complement fiber is exactly the masked calendar
expansion, including the final gap. This is not a statement of equality
in distribution. -/
theorem physical_mask_hword (I : Instance) (l : List (Label I)) (Q : Finset (Label I)) (ρ : Order I) (lo : ℝ)
    (hl : l.Pairwise (· < ·)) (hQ : ∀ i ∈ Q, i ∈ l)
    (π : FrozenOutside Q ρ) :
    let parsed := parseBand (l.map (tokenAt Q (I.size ∘ ρ) lo))
    let rows := parsed.1
    let hc : Q.card = (normalRows rows).card := (token_calendar_count l Q (I.size ∘ ρ) lo hl hQ).1.symm
    let D := calendarOfRows rows
    l.map (I.size ∘ π.val) = D.expanded (I.size ∘ chronologicalStock Q hc ρ) (chronologicalFrozen Q hc ρ π)
      ((normalRows rows).card+(middleRows rows).card) ++ parsed.2 := by
  dsimp only
  let xs := l.map (tokenAt Q (I.size ∘ ρ) lo)
  let rows := (parseBand xs).1
  let hc : Q.card = (normalRows rows).card := (token_calendar_count l Q (I.size ∘ ρ) lo hl hQ).1.symm
  let D := calendarOfRows rows
  let v := I.size ∘ chronologicalStock Q hc ρ
  let σ := chronologicalFrozen Q hc ρ π
  change l.map (I.size ∘ π.val) = D.expanded v σ ((normalRows rows).card+(middleRows rows).card) ++ (parseBand xs).2
  rw [calendarOfRows_emit]
  have hfeed : List.ofFn (fun j => v (σ j)) = (l.filter (fun i => decide (i ∈ Q))).map (I.size ∘ π.val) := by
    rw [sorted_positions_filter l Q hl hQ]
    exact chronological_sizes Q hc ρ π I.size
  rw [hfeed,band_parse_roundtrip]
  exact (emit_token_block (P := Label I) l Q (I.size ∘ ρ) (I.size ∘ π.val) lo (fun i _ hi => congrArg I.size (π.property i hi))).symm

/-- The physical words of a fixed mask satisfy the audited high-block
estimate. The highest band stays fixed for every word in the fiber. -/
theorem physical_mask_high_budget (I : Instance) (l : List (Label I)) (R : Finset (Label I)) (ρ : Order I)
    (lo hi : ℝ) (s : State) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) (hl : l.Pairwise (· < ·))
    (hR : ∀ i ∈ R, i ∈ l) (hlo : ∀ i ∈ l, i ∉ R → I.size (ρ i) ≤ lo)
    (survives : ∀ π : FrozenOutside (freeBlockPositions R (fun x => hi < I.size x) ρ) ρ,
      ∃ p : Fin s.length, (lo ≤ 1-s.get p ∧ 1-s.get p ≤ hi) ∧
        ∀ j : Fin (l.map (I.size ∘ π.val)).length, blockDest s (l.map (I.size ∘ π.val)) j ≠ p.val) :
    let Q := freeBlockPositions R (fun x => hi < I.size x) ρ
    let q := (l.filter (fun i => decide (lo < I.size (ρ i) ∧ I.size (ρ i) ≤ hi))).length
    mean (fun π : FrozenOutside Q ρ => (((runFrom s (l.map (I.size ∘ π.val))).length-s.length:ℕ):ℝ)) ≤
      (13/10:ℝ)*restrictedCost I (R.map ρ.toEmbedding)+2*(q:ℝ)+272*(1+(Q.card:ℝ)^(7/8:ℝ)) := by
  dsimp only
  let Q := freeBlockPositions R (fun x => hi < I.size x) ρ
  let xs := l.map (tokenAt Q (I.size ∘ ρ) lo)
  let rows := (parseBand xs).1
  let D := calendarOfRows rows
  have hQ : ∀ i ∈ Q, i ∈ l := fun i h => hR i (Finset.mem_filter.mp h).1
  obtain ⟨hc,hm⟩ := token_calendar_count l Q (I.size ∘ ρ) lo hl hQ
  change (normalRows rows).card = Q.card at hc
  change (middleRows rows).card = _ at hm
  let stock := chronologicalStock Q hc.symm ρ
  let e := chronologicalFrozen Q hc.symm ρ
  have hhor (i : Fin (normalRows rows).card) : ((Q.orderEmbOfFin hc.symm) i) ∈ Q := Q.orderEmbOfFin_mem hc.symm i
  have hstock (i : Fin (normalRows rows).card) : stock i ∈ R.map ρ.toEmbedding :=
    Finset.mem_map.mpr ⟨Q.orderEmbOfFin hc.symm i,(Finset.mem_filter.mp (hhor i)).1,rfl⟩
  have hwide (i : Fin (normalRows rows).card) : hi < I.size (stock i) := (Finset.mem_filter.mp (hhor i)).2
  have htok : ∀ tok ∈ xs, match tok with | .gap x => x ≤ lo | .middle x => 0 < x ∧ x ≤ 1 | .ordinary => True := by
    intro tok ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    by_cases he : i ∈ Q
    · simp only [tokenAt,if_pos he]
    · by_cases hv : I.size (ρ i) ≤ lo
      · simpa only [tokenAt,if_neg he,Function.comp_apply,if_pos hv] using hv
      · simpa only [tokenAt,if_neg he,Function.comp_apply,if_neg hv] using And.intro (I.size_pos (ρ i)) (I.size_le_one (ρ i))
  obtain ⟨hmeta,htail⟩ := parseBand_valid xs lo htok
  have hgaps (j : Fin ((normalRows rows).card+(middleRows rows).card)) : ∀ x ∈ D.gaps j, x ≤ lo :=
    (hmeta _ (List.get_mem _ (Fin.cast (rowCount rows) j))).1
  have hmid (j : Fin (middleRows rows).card) : 0 < D.band j ∧ D.band j ≤ 1 := by
    let i := ((middleRows rows).orderIsoOfFin rfl j).val
    have hi' : i ∉ normalRows rows := Finset.mem_compl.mp ((middleRows rows).orderIsoOfFin rfl j).property
    have he : (rows.get i).2 ≠ none := by
      intro H
      apply hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [H]; rfl⟩
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp he
    change 0 < ((rows.get i).2.getD 0) ∧ ((rows.get i).2.getD 0) ≤ 1
    rw [hx,Option.getD_some]
    exact (hmeta _ (List.get_mem _ i)).2 x hx
  have h := reindexed_high_block_budget I (R.map ρ.toEmbedding) _ _ stock e lo hi s hs D _ hgaps htail hmid hstock hwide
    (fun π => l.map (I.size ∘ π.val)) (physical_mask_hword I l Q ρ lo hl hQ)
    (fun π x hx => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact I.size_pos _) survives
  have hq : (l.filter (fun i => decide (i ∉ Q ∧ lo < I.size (ρ i)))).length =
      (l.filter (fun i => decide (lo < I.size (ρ i) ∧ I.size (ρ i) ≤ hi))).length := by
    congr 1
    apply List.filter_congr
    intro i hi'
    have he : (i ∉ Q ∧ lo < I.size (ρ i)) ↔ (lo < I.size (ρ i) ∧ I.size (ρ i) ≤ hi) := by
      constructor
      · intro ⟨hq,hlo'⟩
        have hR' : i ∈ R := by by_contra hh; exact (not_le_of_gt hlo') (hlo i hi' hh)
        exact ⟨hlo',le_of_not_gt (fun hh => hq (Finset.mem_filter.mpr ⟨hR',hh⟩))⟩
      · intro ⟨hlo',hhi'⟩
        exact ⟨fun hh => not_lt_of_ge hhi' (Finset.mem_filter.mp hh).2,hlo'⟩
    by_cases h : i ∉ Q ∧ lo < I.size (ρ i)
    · rw [decide_eq_true h,decide_eq_true (he.mp h)]
    · rw [decide_eq_false h,decide_eq_false (fun hh => h (he.mpr hh))]
  change _ ≤ _ + 2*((middleRows rows).card:ℝ)+272*(1+((normalRows rows).card:ℝ)^(7/8:ℝ)) at h
  change (middleRows rows).card = (l.filter (fun i => decide (i ∉ Q ∧ lo < I.size (ρ i)))).length at hm
  rw [hc,hm,hq] at h
  exact h

end
end BFAsymptotic
