import BFAsymptotic.ThresholdOrderedRows

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- A reference label determines every nonordinary token and its size.
A free address contributes only an ordinary placeholder. -/
def tokenAt {P : Type*} (Q : Finset P) (v : P → ℝ) (lo : ℝ) (i : P) : BandToken :=
  if i ∈ Q then .ordinary else if v i ≤ lo then .gap (v i) else .middle (v i)

theorem emit_token_block {P : Type*} [DecidableEq P] (l : List P) (Q : Finset P) (v w : P → ℝ) (lo : ℝ)
    (hf : ∀ i ∈ l, i ∉ Q → w i = v i) :
    emitTokens (l.map (tokenAt Q v lo)) ((l.filter (fun i => decide (i ∈ Q))).map w) = l.map w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := ih (fun j hj => hf j (by simp [hj]))
    by_cases h : i ∈ Q
    · simp only [List.map_cons,tokenAt,if_pos h,List.filter_cons,decide_eq_true h,if_true,emitTokens,
        List.head?_cons,Option.getD_some,List.tail_cons,hi]
    · have he := hf i (by simp) h
      by_cases hr : v i ≤ lo
      · simp only [List.map_cons,tokenAt,if_neg h,if_pos hr,List.filter_cons,decide_eq_false h,
          Bool.false_eq_true,if_false,emitTokens,hi,he]
      · simp only [List.map_cons,tokenAt,if_neg h,if_neg hr,List.filter_cons,decide_eq_false h,
          Bool.false_eq_true,if_false,emitTokens,hi,he]

/-- The parsed metadata comes from fixed labels. In particular a literal
middle slot cannot have been created by a later fill or a BF decision. -/
theorem parseBand_valid (xs : List BandToken) (lo : ℝ)
    (h : ∀ tok ∈ xs, match tok with
      | .gap x => x ≤ lo
      | .middle x => 0 < x ∧ x ≤ 1
      | .ordinary => True) :
    (∀ r ∈ (parseBand xs).1, (∀ x ∈ r.1, x ≤ lo) ∧ (∀ y, r.2 = some y → 0 < y ∧ y ≤ 1)) ∧
      ∀ x ∈ (parseBand xs).2, x ≤ lo := by
  induction xs with
  | nil => simp [parseBand]
  | cons tok xs ih =>
    obtain ⟨hrows,ht⟩ := ih (fun y hy => h y (by simp [hy]))
    have htok := h tok (by simp)
    cases tok with
    | ordinary =>
      refine ⟨fun r hr => ?_,ht⟩
      simp only [parseBand,List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp
      · exact hrows r hr
    | middle y =>
      refine ⟨fun r hr => ?_,ht⟩
      simp only [parseBand,List.mem_cons] at hr
      rcases hr with rfl | hr
      · refine ⟨fun _ hn => (List.not_mem_nil hn).elim,?_⟩
        intro z hz
        exact (Option.some.inj hz) ▸ (show 0 < y ∧ y ≤ 1 from htok)
      · exact hrows r hr
    | gap y =>
      cases he : (parseBand xs).1 with
      | nil =>
        simp only [parseBand,he,List.not_mem_nil,List.mem_cons]
        refine ⟨fun _ hn => hn.elim,fun z hz => ?_⟩
        rcases hz with rfl | hz
        · exact htok
        · exact ht z hz
      | cons r rs =>
        obtain ⟨g,o⟩ := r
        rw [he] at hrows
        simp only [parseBand,he]
        refine ⟨fun r hr => ?_,ht⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · have hh := hrows (g,o) (by simp)
          refine ⟨fun z hz => ?_,hh.2⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact htok
          · exact hh.1 z hz
        · exact hrows r (by simp [hr])

private def isMiddle : BandToken → Bool
  | .middle _ => true
  | _ => false

private theorem parse_middle_count (xs : List BandToken) :
    ((parseBand xs).1.filter (fun r => r.2.isSome)).length = (xs.filter isMiddle).length := by
  induction xs with
  | nil => rfl
  | cons tok xs ih =>
    cases tok with
    | middle x => simpa [parseBand,isMiddle] using congrArg (fun n : ℕ => n+1) ih
    | ordinary => simpa [parseBand,isMiddle] using ih
    | gap x =>
      cases h : (parseBand xs).1 with
      | nil => simpa [parseBand,h,isMiddle] using ih
      | cons r rs => obtain ⟨g,o⟩ := r; cases o <;> simpa [parseBand,h,isMiddle] using ih

/-- Sorted physical positions of a block, without using sizes. -/
theorem sorted_positions_filter {n : ℕ} (l : List (Fin n)) (Q : Finset (Fin n))
    (hl : l.Pairwise (· < ·)) (hQ : ∀ i ∈ Q, i ∈ l) :
    (l.filter (fun i => decide (i ∈ Q))) = List.ofFn (Q.orderEmbOfFin rfl) := by
  rw [ordered_finRange]
  have hp : (l.filter (fun i => decide (i ∈ Q))).Perm ((List.finRange n).filter (fun i => decide (i ∈ Q))) := by
    apply (List.perm_ext_iff_of_nodup (hl.nodup.filter _) ((List.nodup_finRange n).filter _)).2
    intro i
    exact ⟨fun h => List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp h).2⟩,fun h => by
      have hi := of_decide_eq_true (List.mem_filter.mp h).2
      exact List.mem_filter.mpr ⟨hQ i hi,decide_eq_true hi⟩⟩
  exact List.eq_of_perm_of_sorted hp ((hl.imp (fun h => LT.lt.le h)).filter _)
    (((List.pairwise_lt_finRange n).imp (fun h => LT.lt.le h)).filter _)

/-- Counting a row filter by the actual chronological indices. -/
theorem row_filter_card (rows : BandRows) (p : (List ℝ × Option ℝ) → Bool) :
    ((Finset.univ : Finset (Fin rows.length)).filter (fun i => p (rows.get i) = true)).card = (rows.filter p).length := by
  have he : (List.finRange rows.length).map rows.get = rows := by
    change (List.ofFn (fun i : Fin rows.length => i)).map rows.get = rows
    simpa only [List.map_ofFn,Function.comp_def,List.get_eq_getElem] using List.ofFn_getElem rows
  have hh : ((List.finRange rows.length).filter (fun i => p (rows.get i))).map rows.get = rows.filter p := by
    calc
      _ = ((List.finRange rows.length).map rows.get).filter p := by rw [List.filter_map]; rfl
      _ = _ := congrArg (List.filter p) he
  have h := congrArg List.length hh
  have hC : ((List.finRange rows.length).filter (fun i => p (rows.get i))).toFinset =
      (Finset.univ : Finset (Fin rows.length)).filter (fun i => p (rows.get i) = true) := by ext i; simp
  rw [← hC,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  simpa only [List.length_map] using h

/-- Count the free slots and retained interference slots, without
peeking at any realized placements. -/
theorem token_calendar_count {n : ℕ} (l : List (Fin n)) (Q : Finset (Fin n)) (v : Fin n → ℝ) (lo : ℝ)
    (hl : l.Pairwise (· < ·)) (hQ : ∀ i ∈ Q, i ∈ l) :
    let rows := (parseBand (l.map (tokenAt Q v lo))).1
    (normalRows rows).card = Q.card ∧
    (middleRows rows).card = (l.filter (fun i => decide (i ∉ Q ∧ lo < v i))).length := by
  dsimp only
  let xs := l.map (tokenAt Q v lo)
  let rows := (parseBand xs).1
  have ho (i : Fin n) : (match tokenAt Q v lo i with | .ordinary => true | _ => false) = decide (i ∈ Q) := by
    by_cases h : i ∈ Q
    · simp only [tokenAt,if_pos h,decide_eq_true h]
    · simp only [tokenAt,if_neg h,decide_eq_false h]
      by_cases hi : v i ≤ lo <;> simp [hi]
  have hm (i : Fin n) : isMiddle (tokenAt Q v lo i) = decide (i ∉ Q ∧ lo < v i) := by
    by_cases hi : i ∈ Q
    · simp [tokenAt,hi,isMiddle]
    · by_cases hv : v i ≤ lo
      · simp only [tokenAt,if_neg hi,if_pos hv,isMiddle,not_lt_of_ge hv,and_false,decide_false]
      · rw [tokenAt,if_neg hi,if_neg hv]
        exact (decide_eq_true ⟨hi,lt_of_not_ge hv⟩).symm
  change (normalRows rows).card=Q.card ∧ (middleRows rows).card=_
  constructor
  · rw [normalRows,row_filter_card rows (fun r => r.2.isNone)]
    have h := parseBand_ordinary_count xs
    dsimp only [xs] at h
    rw [List.filter_map] at h
    simp only [List.length_map] at h
    have hfilter : l.filter ((fun tok => match tok with | .ordinary => true | _ => false) ∘ tokenAt Q v lo) =
        l.filter (fun i => decide (i ∈ Q)) := List.filter_congr (fun i _ => ho i)
    have hlen : (l.filter (fun i => decide (i ∈ Q))).length = Q.card := by
      rw [sorted_positions_filter l Q hl hQ,List.length_ofFn]
    exact h.trans ((congrArg List.length hfilter).trans hlen)
  · have he : middleRows rows = Finset.univ.filter (fun i => (rows.get i).2.isSome = true) := by
      ext i
      cases h : (rows.get i).2 <;> simp only [middleRows,normalRows,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,h,Option.isNone_none,Option.isSome_none,Option.isNone_some,Option.isSome_some,reduceCtorEq,not_true_eq_false,not_false_eq_true]
    rw [he,row_filter_card rows (fun r => r.2.isSome)]
    have h := parse_middle_count xs
    dsimp only [xs] at h
    rw [List.filter_map] at h
    simp only [List.length_map] at h
    have hfilter : l.filter (isMiddle ∘ tokenAt Q v lo) = l.filter (fun i => decide (i ∉ Q ∧ lo < v i)) :=
      List.filter_congr (fun i _ => hm i)
    rw [hfilter] at h
    exact h

end
end BFAsymptotic
