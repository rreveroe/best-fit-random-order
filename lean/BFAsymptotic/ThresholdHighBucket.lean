import BFAsymptotic.ThresholdHighInventory

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Old wide boxes touched by a core item number at most the number of
core arrivals. All other touched old wide boxes pay filler volume. -/
theorem touched_wide_count (s : State) (xs : List ℝ) (t : ℝ) (ht : 0 < t)
    (hx : ∀ x ∈ xs, 0 < x) (E : Finset (Fin s.length))
    (hw : ∀ j ∈ E, t ≤ 1-s.get j) (hhit : ∀ j ∈ E, ∃ a : Fin xs.length, blockDest s xs a = j.val) :
    (E.card:ℝ) ≤ ((xs.filter (fun x => decide (t < x))).length:ℝ)+1+2*fillerVolume t xs/t := by
  let C := E.filter (fun j => ∃ a : Fin xs.length, t < xs.get a ∧ blockDest s xs a = j.val)
  let A := Finset.univ.filter (fun a : Fin xs.length => t < xs.get a)
  let B := E\C
  have hC : C.card ≤ A.card := by
    have hex (j : ↥C) := (Finset.mem_filter.mp j.property).2
    let f (j : ↥C) : ↥A := ⟨Classical.choose (hex j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Classical.choose_spec (hex j)).1⟩⟩
    apply Finset.card_le_card_of_injective (f := f)
    intro i j he
    have hi := (Classical.choose_spec (hex i)).2
    have hj := (Classical.choose_spec (hex j)).2
    have hm := congrArg (fun a : ↥A => blockDest s xs a.val) he
    exact Subtype.ext (Fin.ext (hi.symm.trans (hm.trans hj)))
  have hA : A.card = (xs.filter (fun x => decide (t < x))).length := by
    have h : ((List.finRange xs.length).filter (fun i : Fin xs.length => decide (t < xs.get i))).map xs.get =
        xs.filter (fun x => decide (t < x)) := by
      have he : (List.finRange xs.length).map xs.get = xs := by
        change (List.ofFn (fun i : Fin xs.length => i)).map xs.get = xs
        simpa only [List.map_ofFn,Function.comp_def,List.get_eq_getElem] using List.ofFn_getElem xs
      calc
        _ = ((List.finRange xs.length).map xs.get).filter (fun x => decide (t < x)) := by rw [List.filter_map]; rfl
        _ = _ := congrArg (List.filter (fun x => decide (t < x))) he
    have hy := congrArg List.length h
    simpa [A,← List.toFinset_card_of_nodup ((List.nodup_finRange xs.length).filter _),List.toFinset_filter] using hy
  have hB := filler_only_wide_count s xs t ht hx B
    (fun j h => hw j (Finset.mem_sdiff.mp h).1) (fun j h => hhit j (Finset.mem_sdiff.mp h).1)
    (fun j h a ha => le_of_not_gt fun hlt => (Finset.mem_sdiff.mp h).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,a,hlt,ha⟩))
  have hsplit : B.card+C.card = E.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hs : (E.card:ℝ) = B.card+C.card := by exact_mod_cast hsplit.symm
  have hc : (C.card:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast hC
  rw [hA] at hc
  linarith only [hc,hB,hs]

/-- A large bucket selected from the head has a survivor for every
possible future word with the advertised deterministic volume budget.
The survivor is an existential path witness only. -/
theorem high_bucket_survives (s : State) (xs : List ℝ) (t : ℝ) (ht : 0 < t)
    (hx : ∀ x ∈ xs, 0 < x) {K : ℕ} (key : Fin s.length → Fin K) (j : Fin K)
    (hB : ((headBucket s t key j).card:ℝ) > ((xs.filter (fun x => decide (t < x))).length:ℝ)+1+2*fillerVolume t xs/t) :
    ∃ i ∈ headBucket s t key j, ∀ a : Fin xs.length, blockDest s xs a ≠ i.val := by
  by_contra! h
  have he := touched_wide_count s xs t ht hx (headBucket s t key j)
    (fun i hi => (Finset.mem_filter.mp hi).2.1) h
  exact (not_le_of_gt hB) he

/-- Choosing a large head bucket uses only head loads, keys and an
advertised bound (which may come from the fixed filler calendar). -/
theorem select_head_bucket (s : State) (t : ℝ) {K : ℕ} (key : Fin s.length → Fin K) (Q : ℕ)
    (h : K*Q < ((Finset.univ : Finset (Fin s.length)).filter (fun i => t ≤ 1-s.get i)).card) :
    ∃ j, Q < (headBucket s t key j).card := by
  by_contra! hn
  let W := (Finset.univ : Finset (Fin s.length)).filter (fun i => t ≤ 1-s.get i)
  have hs : ∑ j, (headBucket s t key j).card = W.card := by
    have he := Finset.sum_card_fiberwise_eq_card_filter W Finset.univ key
    simpa [W,headBucket,Finset.filter_filter] using he
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin K) _ => hn j)
  rw [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  exact (not_le_of_gt h) hb

end
end BFAsymptotic
