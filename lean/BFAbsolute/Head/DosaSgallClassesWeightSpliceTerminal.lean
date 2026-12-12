import BFAbsolute.Head.DosaSgallClassesWeightSpliceCapped

/-! Light-terminal D.2 with only bonus floors. Each edge may use its own
local designated huge label, because it only pays its successor's bonus. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

/-- Actual BF capacity allows at most one huge receipt in a bin. -/
private theorem huge_receipt_unique {b : Fin (bins I π)} {j k : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) (hk : k ∈ receipts I π b.val I.n)
    (hsj : 1 / 2 < I.size (π j)) (hsk : 1 / 2 < I.size (π k)) : j = k := by
  by_contra hn
  classical
  have hsub : ({j, k} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n := by
    simp [Finset.insert_subset_iff, hj, hk]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => I.size (π a)) hsub
    (fun a _ _ => (I.size_pos (π a)).le)
  rw [Finset.sum_pair hn, ← load_eq_sum_receipts I π _ _ le_rfl, load_eq_get _ b] at h
  have hc := ((prefix_invariant I π I.n).1 _ (List.get_mem _ b)).2
  linarith only [h, hc, hsj, hsk]

private theorem bonusFloor_large {x : ℝ} (hx : 1 / 3 ≤ x) : bonusFloor x = 1 / 10 := by
  unfold bonusFloor
  rw [min_eq_left (by linarith only [hx]), max_eq_right (by norm_num)]

/-- On one bin the floor is exactly an existing modified bonus obtained by
locally discounting its unique huge receipt, if present. This designation is
NOT used for the actual optimal rows or on any other bin. -/
theorem exists_local_floor_designation (b : Fin (bins I π)) :
    ∃ f : Option (Label I), ∀ j ∈ receipts I π b.val I.n,
      modifiedBonus I.size none f (π j) = bonusFloor (I.size (π j)) := by
  classical
  by_cases h : ∃ j ∈ receipts I π b.val I.n, 1 / 2 < I.size (π j)
  · obtain ⟨j, hj, hj'⟩ := h
    refine ⟨some (π j), fun k hk => ?_⟩
    by_cases he : j = k
    · subst k
      rw [bonusFloor_large (by linarith only [hj'])]
      simp [modifiedBonus]
    · have hn : ¬ 1 / 2 < I.size (π k) := fun hk' => he (huge_receipt_unique hj hk hj' hk')
      have hne : some (π j) ≠ some (π k) := fun h' => he (π.injective (Option.some.inj h'))
      rw [modifiedBonus, if_neg (by simp), if_neg hne, if_neg hn]
  · refine ⟨none, fun j hj => ?_⟩
    have hn : ¬ 1 / 2 < I.size (π j) := fun hj' => h ⟨j, hj, hj'⟩
    rw [modifiedBonus, if_neg (by simp), if_neg (by simp), if_neg hn]

/-- The actual sum of bonus floors retained in one bin after reservation. -/
noncomputable def retainedFloorBonus (E : Finset (Fin I.n)) (b : Fin (bins I π)) : ℝ :=
  ∑ j ∈ receipts I π b.val I.n \ E, bonusFloor (I.size (π j))

private theorem local_retainedFloor_eq (E : Finset (Fin I.n)) (b : Fin (bins I π))
    {f : Option (Label I)} (hf : ∀ j ∈ receipts I π b.val I.n,
      modifiedBonus I.size none f (π j) = bonusFloor (I.size (π j))) :
    retainedBonus I π none f E b = retainedFloorBonus E b := by
  apply Finset.sum_congr rfl
  intro j hj
  exact hf j (Finset.mem_sdiff.mp hj).1

/-- D.2 with scaled loads and only the retained bonus floors. -/
noncomputable def d2FloorWeight {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n)) : ℝ :=
  ∑ i : Fin (n + 1), ((6 / 5) * bfLoad I π (C i) + retainedFloorBonus E (C i))

private noncomputable def terminalFloorEdge {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π))
    (E : Finset (Fin I.n)) (i : Fin n) : ℝ :=
  (6 / 5) * bfLoad I π (C i.castSucc) + retainedFloorBonus E (C i.succ)

private theorem terminalFloor_sum_eq {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n)) :
    d2FloorWeight C E = (6 / 5) * bfLoad I π (C (Fin.last n)) +
      (∑ i : Fin n, terminalFloorEdge C E i) + retainedFloorBonus E (C 0) := by
  unfold d2FloorWeight terminalFloorEdge
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (6 / 5 : ℝ) * bfLoad I π (C i)),
    Fin.sum_univ_succ (fun i : Fin (n + 1) => retainedFloorBonus E (C i))]
  ring

private theorem terminalFloor_edge_pay {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x) (i : Fin n) :
    1 + (if i ∈ d2Rank23 (π := π) C E mark then (3 / 5 : ℝ) * x else 0) +
      (if i ∈ d2Rank4 (π := π) C E mark then (3 / 10 : ℝ) * x else 0) ≤ terminalFloorEdge C E i := by
  classical
  obtain ⟨c, d, he⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
  obtain ⟨cl, dl, hlast⟩ := ht.ordered_edges i.castSucc (Fin.last n) i.isLt
  have hleft := d1_prior_load_from_light hlast hlight
  obtain ⟨f, hf⟩ := exists_local_floor_designation (I := I) (π := π) (C i.succ)
  have hfe := local_retainedFloor_eq E (C i.succ) hf
  by_cases hel : d2Eligible (π := π) C E mark i
  · have hr : i.succ < Fin.last n := by
      have hne : i.succ.val ≠ n := fun e => hel.1 (Fin.ext e)
      change i.succ.val < n
      have := i.succ.isLt
      omega
    obtain ⟨cr, dr, hright⟩ := ht.ordered_edges i.succ (Fin.last n) hr
    have hpaid : Disjoint (d1Medium I π (C i.succ)) E :=
      Finset.disjoint_left.mpr fun _ hj => Finset.disjoint_left.mp hel.2.1 (Finset.mem_filter.mp hj).1
    have hc := d1_actual_charge he none f hx (by linarith only [hlight, hhalf])
      hleft.le (d1_prior_load_from_light hright hlight).le hpaid
    rw [hfe] at hc
    rcases d1_rank_cases he with h | h | h
    · simpa [d2Rank23, d2Rank4, hel, h, terminalFloorEdge] using hc.1 (Or.inl h)
    · simpa [d2Rank23, d2Rank4, hel, h, terminalFloorEdge] using hc.1 (Or.inr h)
    · simpa [d2Rank23, d2Rank4, hel, h, terminalFloorEdge] using hc.2 h
  · obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
    have unpack (j : Fin I.n) (hj : j ∈ d1Medium I π (C i.succ) \ E) :
        j ∈ receipts I π (C i.succ).val I.n \ E :=
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
    have hc := charge_successor I π none f E (C i.castSucc) (C i.succ)
      (by linarith only [hleft, hx])
      ⟨u, v, huv, unpack u hu, unpack v hv, (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
        (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩
    rw [hfe] at hc
    simpa [d2Rank23, d2Rank4, hel, terminalFloorEdge] using hc

/-- Exact D.2 estimate with capped bonuses, even for `α < 8`. -/
theorem d2_actual_floor_bound {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x) :
    (n + 1 : ℝ) - 1 / 5 + ((3 / 10 : ℝ) * (d2Alpha (π := π) C E mark : ℝ) - 12 / 5) * x ≤
      d2FloorWeight C E := by
  have hl : 4 / 5 - (12 / 5) * x ≤ (6 / 5) * bfLoad I π (C (Fin.last n)) := by linarith only [hlight]
  have hs := light_last_weight_sum Finset.univ _ _ (Finset.subset_univ _) (Finset.subset_univ _) x _
    (terminalFloorEdge C E) hl (fun i _ => terminalFloor_edge_pay ht mark hx hhalf hlight i)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  rw [terminalFloor_sum_eq]
  have hb : 0 ≤ retainedFloorBonus E (C 0) := Finset.sum_nonneg fun j _ => bonusFloor_nonneg (I.size (π j))
  exact (by simpa [d2Alpha, Nat.cast_add, Nat.cast_mul] using hs : _ ≤ _).trans
    (le_add_of_nonneg_right hb)

/-- At alpha eight the capped retained sum pays the required two-tenths
baseline. No modified huge bonus is used in this comparison. -/
theorem d2_floor_of_alpha {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    (hα : 8 ≤ d2Alpha (π := π) C E mark) : (n + 1 : ℝ) - 1 / 5 ≤ d2FloorWeight C E :=
  (light_last_thresholds _ _ _ _ hx (by linarith only [hhalf,hlight])
    (d2_actual_floor_bound ht mark hx hhalf hlight)).2 (by exact_mod_cast hα)

private theorem standard_floor_edge_pay {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)}
    {E : Finset (Fin I.n)} (ht : D2Trace I π C E) (i : Fin n)
    (hl : 2 / 3 ≤ bfLoad I π (C i.castSucc)) : 1 ≤ terminalFloorEdge C E i := by
  obtain ⟨c, d, he⟩ := ht.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
  obtain ⟨u, v, huv, hu, hv⟩ := ht.paid_two i
  have unpack (j : Fin I.n) (hj : j ∈ d1Medium I π (C i.succ) \ E) :
      j ∈ receipts I π (C i.succ).val I.n \ E :=
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
  obtain ⟨f, hf⟩ := exists_local_floor_designation (I := I) (π := π) (C i.succ)
  have hc := charge_successor I π none f E (C i.castSucc) (C i.succ) hl
    ⟨u, v, huv, unpack u hu, unpack v hv, (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
      (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩
  rwa [local_retainedFloor_eq E (C i.succ) hf] at hc

/-- All-large D.2 baseline with bonus floors on the supplied reservation.
In particular the actual freaky witness may be reserved. -/
theorem d2_floor_all_large {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (hl : ∀ i, 2 / 3 ≤ bfLoad I π (C i)) :
    (n + 1 : ℝ) - 1 / 5 ≤ d2FloorWeight C E := by
  have he : (n : ℝ) ≤ ∑ i : Fin n, terminalFloorEdge C E i := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => standard_floor_edge_pay ht i (hl i.castSucc))
  have hfirst : 0 ≤ retainedFloorBonus E (C 0) := Finset.sum_nonneg fun j _ => bonusFloor_nonneg (I.size (π j))
  rw [terminalFloor_sum_eq]
  linarith only [he, hl (Fin.last n), hfirst]

/-- The light-internal baseline with an arbitrary admissible reservation.
Only the light bin's outgoing edge needs the two floor tenths; the later
terminal load absorbs its shortfall. -/
theorem d2_floor_light_internal {n : ℕ} {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (ht : D2Trace I π C E) (k : Fin n) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    (n + 1 : ℝ) - 1 / 5 + (6 / 5) * x < d2FloorWeight C E := by
  classical
  have hpay (i : Fin n) : 1 ≤ terminalFloorEdge C E i + if i = k then (6 / 5) * x else 0 := by
    by_cases he : i = k
    · subst i
      obtain ⟨f, hf⟩ := exists_local_floor_designation (I := I) (π := π) (C k.succ)
      have hbonus := case2_later_paid_bonus ht k k (by change k.val < k.val + 1; omega) none f hx hlight
      rw [local_retainedFloor_eq E (C k.succ) hf] at hbonus
      simp only [terminalFloorEdge, hlight, if_true]
      linarith only [hbonus]
    · have hi : i.castSucc ≠ k.castSucc := fun h' =>
        he (Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) h'))
      have hl : 2 / 3 ≤ bfLoad I π (C i.castSucc) := by
        rcases lt_or_gt_of_ne hi with hbefore | hafter
        · obtain ⟨a, b, he⟩ := ht.ordered_edges _ _ hbefore
          have hm := d1_prior_load_from_light he (x := x / 2) (by linarith only [hlight])
          linarith only [hm, hx]
        · linarith only [(case2_later_geometry ht k hafter hx hlight).1, hx]
      simpa only [if_neg he, add_zero] using standard_floor_edge_pay ht i hl
  have he : (n : ℝ) ≤ (∑ i : Fin n, terminalFloorEdge C E i) + (6 / 5) * x := by
    simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => hpay i)
  have hlast := (case2_later_geometry ht k (show k.castSucc < Fin.last n from k.isLt) hx hlight).1
  have hfirst : 0 ≤ retainedFloorBonus E (C 0) := Finset.sum_nonneg fun j _ => bonusFloor_nonneg (I.size (π j))
  rw [terminalFloor_sum_eq]
  linarith only [he, hlast, hfirst]

variable (s : ClassSelection I π)

/-- With no reservation the floor chain is exactly the classified set sum. -/
theorem regularChain_floor_eq_empty {n : ℕ} (hc : s.regularBins.card = n + 1) :
    d2FloorWeight (s.regularChain hc).toEmbedding ∅ = ∑ b ∈ s.regularBins, floorBinWeight b := by
  rw [← s.regularChain_map_univ hc, Finset.sum_map]
  simp only [d2FloorWeight, retainedFloorBonus, floorBinWeight, Finset.sdiff_empty]
  rfl

/-- A singleton reservation subtracts exactly one bonus floor when its
actual destination is in the indexed chain. No other bin is discounted. -/
theorem regularChain_floor_eq_singleton {n : ℕ} (hc : s.regularBins.card = n + 1)
    {g : Fin (n + 1)} {j : Fin I.n} (hj : finalDest I π j = s.regularChain hc g) :
    d2FloorWeight (s.regularChain hc).toEmbedding {j} =
      (∑ b ∈ s.regularBins, floorBinWeight b) - bonusFloor (I.size (π j)) := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let w (i : Fin I.n) := bonusFloor (I.size (π i))
  have hlocal (i : Fin (n + 1)) :
      ((6 / 5) * bfLoad I π (C i) + retainedFloorBonus {j} (C i)) +
        (if i = g then w j else 0) = floorBinWeight (C i) := by
    by_cases he : i = g
    · subst i
      have hmem : j ∈ receipts I π (C g).val I.n := mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val hj).symm⟩
      have he := Finset.sum_erase_add (receipts I π (C g).val I.n) w hmem
      unfold retainedFloorBonus
      rw [floorBinWeight_eq, if_pos rfl, Finset.sdiff_singleton_eq_erase, add_assoc]
      exact congrArg (fun t : ℝ => (6 / 5) * bfLoad I π (C g) + t) he
    · have hmem : j ∉ receipts I π (C i).val I.n := by
        intro h
        have hj' : finalDest I π j = C i := Fin.ext (mem_receipts.mp h).2.symm
        exact he (C.injective (hj'.symm.trans hj))
      simp only [if_neg he, add_zero, retainedFloorBonus, Finset.sdiff_singleton_eq_erase,
        Finset.erase_eq_of_notMem hmem, floorBinWeight_eq]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n + 1)))) rfl (fun i _ => hlocal i)
  rw [Finset.sum_add_distrib] at hs
  have hind : (∑ i : Fin (n + 1), if i = g then w j else 0) = w j := by simp
  rw [hind] at hs
  have htotal : (∑ i : Fin (n + 1), floorBinWeight (C i)) = ∑ b ∈ s.regularBins, floorBinWeight b := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
  rw [htotal] at hs
  exact eq_sub_of_add_eq hs

end BFAbsolute.DosaSgall.ClassSelection
