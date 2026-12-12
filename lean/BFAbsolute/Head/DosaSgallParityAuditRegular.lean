import BFAbsolute.Head.DosaSgallClassesRegular
import BFAbsolute.Head.DosaSgallResidueRow
import BFAbsolute.Head.DosaSgallParityAuditCharges

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- The counted H-bin openers cover all rows at saturation. -/
theorem parity_h_rows_saturated (hH : s.hBins.card = opt I) (r : Fin (opt I)) :
    ∃ B ∈ s.hBins, s.assignment (π (binOpener I π B)) = r := by
  classical
  let f (B : Fin (bins I π)) := s.assignment (π (binOpener I π B))
  have hi : Set.InjOn f s.hBins := by
    intro B hB C hC he
    have hh := s.hItem_unique_in_optRow (s.hBins_opener_isH hB) (s.hBins_opener_isH hC) he
    simpa only [finalDest_binOpener] using congrArg (finalDest I π) (π.injective hh)
  have he : s.hBins.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hi, hH, Finset.card_univ, Fintype.card_fin]
  exact Finset.mem_image.mp (he ▸ Finset.mem_univ r)

/-- Common receipts are not H-items when the H-bin openers saturate the rows. -/
theorem parity_common_non_h (hH : s.hBins.card = opt I) {B : Fin (bins I π)}
    (hB : B ∈ s.commonBins) {a : Fin I.n} (ha : a ∈ receipts I π B.val I.n) :
    ¬ IsHItem I.size s.d0 s.f1 (π a) := by
  intro hh
  obtain ⟨D, hD, hrow⟩ := s.parity_h_rows_saturated hH (s.assignment (π a))
  have he := π.injective (s.hItem_unique_in_optRow (s.hBins_opener_isH hD) hh hrow)
  have hDest : finalDest I π a = B := Fin.ext (mem_receipts.mp ha).2.symm
  have hDB : D = B := by simpa only [finalDest_binOpener, hDest] using congrArg (finalDest I π) he
  have hh' : D ∈ s.commonBins := hDB.symm ▸ hB
  exact Finset.disjoint_left.mp s.hBins_big_common_disjoint (Finset.mem_union_left _ hD) hh'

private theorem parity_two_geometry {P B : Fin (bins I π)} {u v a : Fin I.n}
    (h : D1Edge I π P B u v) (hc : (receipts I π B.val I.n).card = 2)
    (ha : a ∈ receipts I π B.val I.n) :
    ∃ b, a ≠ b ∧ receipts I π B.val I.n = {a,b} ∧
      a ∈ d1Medium I π B ∧ b ∈ d1Medium I π B := by
  classical
  obtain ⟨hu, hv⟩ := d1_opening_nonsmall h
  have huR := (Finset.mem_filter.mp hu).1
  have hvR := (Finset.mem_filter.mp hv).1
  have huv : u ≠ v := by
    intro he
    have hh := h.pair.adjacent
    rw [he] at hh
    omega
  have he : ({u,v} : Finset (Fin I.n)) = receipts I π B.val I.n := by
    apply Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, huR, hvR])
    rw [hc, Finset.card_pair huv]
  rw [← he, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨v, huv, he.symm, hu, hv⟩
  · exact ⟨u, huv.symm, by simpa [Finset.pair_comm] using he.symm, hv, hu⟩

private theorem parity_low_pos_of_medium {a : Label I} (haH : ¬ IsHItem I.size s.d0 s.f1 a)
    (ha : 1 / 6 < I.size a) :
    0 < modifiedBonus I.size s.d0 s.f1 a ∧ modifiedBonus I.size s.d0 s.f1 a ≤ 1 / 10 := by
  have hh : 0 < bonusFloor (I.size a) :=
    lt_of_lt_of_le (lt_min (by norm_num) (by linarith only [ha])) (le_max_right _ _)
  refine ⟨hh.trans_le (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos a).le), ?_⟩
  unfold modifiedBonus
  rw [if_neg (fun he => haH (Or.inl he))]
  split_ifs with hf hh
  · exact le_rfl
  · exact (haH (Or.inr ⟨hh,hf⟩)).elim
  · exact max_le (by norm_num) (min_le_left _ _)

theorem parity_global_reserved_upper (r : Fin (opt I)) (reserve : ℝ)
    (h : (∑ a ∈ Finset.univ.filter (fun a : Label I => s.assignment a = r),
      itemWeight I.size s.d0 s.f1 a) ≤ 8/5 + reserve) :
    (∑ a : Label I, itemWeight I.size s.d0 s.f1 a) ≤ (17/10 : ℝ) * opt I - 1/10 + reserve := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ s.assignment (itemWeight I.size s.d0 s.f1)]
  let w (r : Fin (opt I)) := ∑ a ∈ Finset.univ.filter (fun a : Label I => s.assignment a = r),
    itemWeight I.size s.d0 s.f1 a
  change (∑ r, w r) ≤ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
  have hh : (∑ j ∈ (Finset.univ : Finset (Fin (opt I))).erase r, w j) ≤
      ((opt I : ℝ) - 1) * (17/10) := by
    have ht := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (opt I))).erase r)
      (g := fun _ => (17/10 : ℝ)) (fun j _ =>
        (row_weight_le I s.assignment s.feasible s.d0 s.f1 s.d0_small s.f1_huge s.f1_of_row j).1)
    have hn : (0 : ℕ) < opt I := Nat.zero_lt_of_lt r.isLt
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one] at ht
    exact ht
  linarith only [hh, h]

private theorem parity_pair_sdiff {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) : ({a,b} : Finset α) \ {a,c} = {b} := by
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hn⟩
    · exact (hn (Or.inl rfl)).elim
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, fun h => h.elim hab.symm hbc⟩

set_option maxHeartbeats 900000 in
/-- Extract the actual two reserved labels, the offline discount, and the
joint incoming charge on the actual regular chain. The collision needs
no admissibility premise and has no dependency on E.4. -/
theorem parity_regular_collision_replacement {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hPairs : s.AdjacentClassPairs) (hH : s.hBins.card = opt I)
    (hΔ : ∀ t, s.d0 = some t → 1/2 - I.size t < 1/6)
    (i j : Fin n) (hij : i < j) (a c : Fin I.n)
    (ha : a ∈ receipts I π (s.regularChain hc i.succ).val I.n)
    (hc' : c ∈ receipts I π (s.regularChain hc j.succ).val I.n)
    (hTwoI : (receipts I π (s.regularChain hc i.succ).val I.n).card = 2)
    (hTwoJ : (receipts I π (s.regularChain hc j.succ).val I.n).card = 2)
    (hRow : s.assignment (π a) = s.assignment (π c))
    (hHeavy : 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a)),
      itemWeight I.size s.d0 s.f1 t) :
    let C := (s.regularChain hc).toEmbedding
    let E : Finset (Fin I.n) := {a,c}
    let reserve := ∑ t ∈ E, modifiedBonus I.size s.d0 s.f1 (π t)
    ∃ z, s.d0 = some z ∧
      rowReserved I.size s.d0 s.f1 (Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a))) =
        E.map π.toEmbedding ∧
      (∑ t : Label I, itemWeight I.size s.d0 s.f1 t) ≤ (17/10 : ℝ) * opt I - 1/10 + reserve ∧
      ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2/3 - u ≤ bfLoad I π (C j.succ) →
        2/3 - v ≤ bfLoad I π (C j.castSucc) →
        2 - (6/5) * (1/2 - I.size z) - (3/5) * u - (6/5) * v ≤
          d2EdgeCharge C E s.d0 s.f1 i + d2EdgeCharge C E s.d0 s.f1 j := by
  classical
  let C := (s.regularChain hc).toEmbedding
  let E : Finset (Fin I.n) := {a,c}
  let A := Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a))
  let X (t : Fin I.n) := I.size (π t)
  let M (t : Fin I.n) := modifiedBonus I.size s.d0 s.f1 (π t)
  let he := s.d2Trace_empty hPairs hc
  have hij' : i.succ < j.succ := by change i.val + 1 < j.val + 1; omega
  obtain ⟨g,h,hi⟩ := he.ordered_edges i.castSucc i.succ (by change i.val < i.val + 1; omega)
  obtain ⟨g',h',hj⟩ := he.ordered_edges j.castSucc j.succ (by change j.val < j.val + 1; omega)
  obtain ⟨g'',h'',hijEdge⟩ := he.ordered_edges i.succ j.succ hij'
  obtain ⟨b, hab, hI, haM, hbM⟩ := parity_two_geometry hi hTwoI ha
  obtain ⟨e, hce, hJ, hcM, heM⟩ := parity_two_geometry hj hTwoJ hc'
  have hdiff {x y : Fin I.n} (hx : x ∈ receipts I π (C i.succ).val I.n)
      (hy : y ∈ receipts I π (C j.succ).val I.n) : x ≠ y := by
    intro hEq
    have hBins : C i.succ = C j.succ := Fin.ext ((mem_receipts.mp hx).2.trans
      ((congrArg (destAt I π) hEq).trans (mem_receipts.mp hy).2.symm))
    exact hij'.ne (C.injective hBins)
  have hbR : b ∈ receipts I π (C i.succ).val I.n := (Finset.mem_filter.mp hbM).1
  have heR : e ∈ receipts I π (C j.succ).val I.n := (Finset.mem_filter.mp heM).1
  change receipts I π (C i.succ).val I.n = {a,b} at hI
  change receipts I π (C j.succ).val I.n = {c,e} at hJ
  have hac := hdiff ha hc'
  have haB := s.regularBins_subset_common (s.regularChain_mem hc i.succ)
  have hcB := s.regularBins_subset_common (s.regularChain_mem hc j.succ)
  have haH := s.parity_common_non_h hH haB ha
  have hbH := s.parity_common_non_h hH haB hbR
  have hcH := s.parity_common_non_h hH hcB hc'
  obtain ⟨D, hD, hdrow⟩ := s.parity_h_rows_saturated hH (s.assignment (π a))
  let d := π (binOpener I π D)
  have hdH : IsHItem I.size s.d0 s.f1 d := s.hBins_opener_isH hD
  have hda : π a ≠ d := fun hh => haH (hh ▸ hdH)
  have hdc : π c ≠ d := fun hh => hcH (hh ▸ hdH)
  have hvol : X a + X c + I.size d ≤ 1 := by
    have hsub : ({π a, π c, d} : Finset (Label I)) ⊆ A := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [A, hRow.symm, d, hdrow]
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
      (fun t _ _ => (I.size_pos t).le)
    rw [Finset.sum_insert (by simp [π.injective.ne hac, hda]), Finset.sum_pair hdc] at hh
    simpa only [X, add_assoc] using hh.trans (s.feasible (s.assignment (π a)))
  have hBL : bfLoad I π (C i.succ) = X a + X b := by
    unfold bfLoad
    rw [load_eq_sum_receipts I π _ _ le_rfl, hI, Finset.sum_pair hab]
  have hCL : bfLoad I π (C j.succ) = X c + X e := by
    unfold bfLoad
    rw [load_eq_sum_receipts I π _ _ le_rfl, hJ, Finset.sum_pair hce]
  have hCross : 1 < X a + X b + X c := by
    have hh := (d1_medium_refusal hijEdge hcM).2
    change 1 - bfLoad I π (C i.succ) < X c at hh
    linarith only [hh, hBL]
  obtain ⟨z, hz⟩ : ∃ z, s.d0 = some z := by
    rcases hdH with hd | ⟨hdg,_⟩
    · exact ⟨d,hd⟩
    · have hbg : 1/2 < X b := by linarith only [hCross, hvol, hdg]
      have hf : s.f1 = some (π b) := by
        by_contra hh
        exact hbH (Or.inr ⟨hbg,hh⟩)
      obtain ⟨z,hz,_⟩ := s.row_of_f1 _ hf
      exact ⟨z,hz⟩
  have hdmin : I.size z ≤ I.size d := by
    rcases hdH with hh | ⟨hh,_⟩
    · rw [Option.some.inj (hz.symm.trans hh)]
    · exact (s.d0_small z hz).trans hh.le
  have hR := regular_residue_row_reserve I.size s.d0 s.f1 A d (by simp [A,d,hdrow]) hdH
    (fun t ht htH => s.hItem_unique_in_optRow htH hdH ((Finset.mem_filter.mp ht).2.trans hdrow.symm))
    (fun t _ => I.size_pos t) (s.feasible _) s.d0_small s.f1_huge
  have hEq : rowReserved I.size s.d0 s.f1 A = E.map π.toEmbedding := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
      have hm : x = a ∨ x = c := by simpa [E] using hx
      rcases hm with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by simp [A], s.parity_low_pos_of_medium haH (Finset.mem_filter.mp haM).2⟩
      · exact Finset.mem_filter.mpr ⟨by simp [A, hRow.symm], s.parity_low_pos_of_medium hcH (Finset.mem_filter.mp hcM).2⟩
    · simpa [E, hac] using hR.2 hHeavy
  have hUpper := s.parity_global_reserved_upper (s.assignment (π a)) (∑ t ∈ E, M t) (by
    simpa only [hEq, Finset.sum_map] using hR.1)
  refine ⟨z,hz,hEq,hUpper,?_⟩
  intro u v hu hv hu' hv'
  have hRetI : retainedBonus I π s.d0 s.f1 E (C i.succ) = M b := by
    unfold retainedBonus
    rw [hI, show ({a,b} : Finset (Fin I.n)) \ E = {b} from parity_pair_sdiff hab (hdiff hbR hc'),
      Finset.sum_singleton]
  have hRetJ : retainedBonus I π s.d0 s.f1 E (C j.succ) = M e := by
    have hE' : E = {c,a} := Finset.pair_comm _ _
    unfold retainedBonus
    rw [hJ, hE', parity_pair_sdiff hce (hdiff ha heR).symm, Finset.sum_singleton]
  unfold d2EdgeCharge
  change _ ≤ (6/5) * bfLoad I π (C i.castSucc) + retainedBonus I π s.d0 s.f1 E (C i.succ) +
    ((6/5) * bfLoad I π (C j.castSucc) + retainedBonus I π s.d0 s.f1 E (C j.succ))
  rw [hRetI,hRetJ]
  exact parity_double_hit_joint_charge _ _ _ _ _ _ _ _ u v _ _ (hΔ _ hz)
    (by linarith only [hdmin]) hvol hCross
    (by linarith only [(d1_medium_refusal hi haM).2])
    (by linarith only [(d1_medium_refusal hj hcM).2])
    (by linarith only [(d1_medium_refusal hj heM).2]) (by rwa [← hCL]) hv' hu hv
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π b)).le)
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π e)).le)

private theorem parity_same_receipt_bin {A B : Fin (bins I π)} {a : Fin I.n}
    (ha : a ∈ receipts I π A.val I.n) (hb : a ∈ receipts I π B.val I.n) : A = B :=
  Fin.ext ((mem_receipts.mp ha).2.trans (mem_receipts.mp hb).2.symm)

/-- An untouched successor contains neither reserved item. -/
theorem parity_collision_disjoint_rest {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π))
    {i j k : Fin n} {a c : Fin I.n}
    (ha : a ∈ receipts I π (C i.succ).val I.n) (hc : c ∈ receipts I π (C j.succ).val I.n)
    (hki : k ≠ i) (hkj : k ≠ j) :
    Disjoint (receipts I π (C k.succ).val I.n) ({a,c} : Finset (Fin I.n)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro u hu hu'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
  rcases hu' with rfl | rfl
  · exact hki (Fin.ext (Nat.succ.inj (congrArg Fin.val (C.injective (parity_same_receipt_bin hu ha)))))
  · exact hkj (Fin.ext (Nat.succ.inj (congrArg Fin.val (C.injective (parity_same_receipt_bin hu hc)))))

/-- A heavy untouched predecessor still pays its standard edge price for
this two-position reserve. No global `D2Trace` with the reserve is required. -/
theorem parity_collision_rest_edge {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π))
    (h : D2Trace I π C ∅) {i j k : Fin n} {a c : Fin I.n}
    (ha : a ∈ receipts I π (C i.succ).val I.n) (hc : c ∈ receipts I π (C j.succ).val I.n)
    (hki : k ≠ i) (hkj : k ≠ j) (hLoad : 2/3 ≤ bfLoad I π (C k.castSucc)) :
    1 ≤ d2EdgeCharge C {a,c} s.d0 s.f1 k := by
  classical
  have hd := parity_collision_disjoint_rest C ha hc hki hkj
  obtain ⟨x,y,hxy⟩ := h.ordered_edges k.castSucc k.succ (by change k.val < k.val + 1; omega)
  obtain ⟨hx,hy⟩ := d1_opening_nonsmall hxy
  have hx' := (Finset.mem_filter.mp hx).1
  have hy' := (Finset.mem_filter.mp hy).1
  have hn : x ≠ y := by
    intro he
    have hh := hxy.pair.adjacent
    rw [he] at hh
    omega
  exact charge_successor I π s.d0 s.f1 {a,c} _ _ hLoad
    ⟨x,y,hn,Finset.mem_sdiff.mpr ⟨hx',Finset.disjoint_left.mp hd hx'⟩,
      Finset.mem_sdiff.mpr ⟨hy',Finset.disjoint_left.mp hd hy'⟩,
      (d1_medium_refusal hxy hx).1,(d1_medium_refusal hxy hy).1⟩

/-- In the all-heavy branch, the untouched actual D.2 edges and the jointly
charged pair prove the retained weight bound with precisely the singleton
surplus loss. -/
theorem parity_collision_all_heavy_bound {n : ℕ} (C : Fin (n + 1) ↪ Fin (bins I π))
    (h : D2Trace I π C ∅) {i j : Fin n} {a c : Fin I.n} (hij : i ≠ j)
    (ha : a ∈ receipts I π (C i.succ).val I.n) (hc : c ∈ receipts I π (C j.succ).val I.n)
    (hLoad : ∀ k, 2/3 ≤ bfLoad I π (C k)) (δ : ℝ)
    (hJoint : 2 - (6/5) * δ ≤ d2EdgeCharge C {a,c} s.d0 s.f1 i +
      d2EdgeCharge C {a,c} s.d0 s.f1 j) :
    (n : ℝ) + 1 - 1/5 - (6/5) * δ ≤ d2RegularWeight C {a,c} s.d0 s.f1 := by
  classical
  let T : Finset (Fin n) := (Finset.univ.erase i).erase j
  let w (k : Fin n) := d2EdgeCharge C {a,c} s.d0 s.f1 k
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.symm]
  have ht := Finset.sum_le_sum (s := T) (f := fun _ => (1 : ℝ)) (g := w) (by
    intro k hk
    obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
    exact s.parity_collision_rest_edge C h ha hc (Finset.mem_erase.mp hk).1 hkj (hLoad k.castSucc))
  have hcard : T.card + 2 = n := by
    have hi' := Finset.card_erase_add_one (Finset.mem_univ i)
    have hj' := Finset.card_erase_add_one hj
    simp only [Finset.card_univ, Fintype.card_fin] at hi'
    change T.card + 1 = _ at hj'
    omega
  have hcardR : (T.card : ℝ) + 2 = n := by exact_mod_cast hcard
  have hsum : (∑ k ∈ T, w k) + w j + w i = ∑ k, w k := by
    rw [show T = _ by rfl, Finset.sum_erase_add _ _ hj,
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hb : 0 ≤ retainedBonus I π s.d0 s.f1 {a,c} (C 0) :=
    Finset.sum_nonneg fun t _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π t)).le)
  rw [d2_regular_weight_eq]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  change 2 - (6/5) * δ ≤ w i + w j at hJoint
  change _ ≤ (6/5) * bfLoad I π (C (Fin.last n)) + (∑ k, w k) + _
  linarith only [ht,hcardR,hsum,hb,hLoad (Fin.last n),hJoint]

/-- Keep the full singleton-dependent coefficient in the actual H-family
charge. The usual strict count bound discards this surplus. -/
theorem parity_h_weight_surplus {z : Label I} (hz : s.d0 = some z) (hh : 2 ≤ s.hBins.card) :
    (s.hBins.card : ℝ) + (6/5) * ((s.hBins.card : ℝ) - 5/2) * (1/2 - I.size z) <
      ∑ B ∈ s.hBins, bfWeight I π s.d0 s.f1 B := by
  classical
  obtain ⟨D, t, hD, ht, rfl⟩ := s.hBins_contains_d0 hz
  let Δ := (1/2 : ℝ) - I.size (π t)
  let w := bfWeight I π s.d0 s.f1
  have hd : w D = 1 - (9/5) * Δ := by
    unfold w bfWeight
    rw [ht.1, Finset.sum_singleton, itemWeight, modifiedBonus, if_pos hz]
    dsimp [Δ]
    linarith
  have hp (B : Fin (bins I π)) (hB : B ∈ s.hBins.erase D) : 1 + (6/5) * Δ < w B := by
    obtain ⟨hne,hB⟩ := Finset.mem_erase.mp hB
    let q := binOpener I π B
    have hq := binOpener_mem I π B
    have hqD : s.d0 ≠ some (π q) := by
      intro he
      have he' := π.injective (Option.some.inj (hz.symm.trans he))
      have ht' : t ∈ receipts I π D.val I.n := by rw [ht.1]; simp
      have hq' : q ∈ receipts I π D.val I.n := by rw [← he']; exact ht'
      exact hne (parity_same_receipt_bin hq hq')
    have hH := s.hBins_opener_isH hB
    rcases hH with hs | ⟨hg,hf⟩
    · exact (hqD hs).elim
    have hBon : 2/5 ≤ ∑ j ∈ receipts I π B.val I.n, modifiedBonus I.size s.d0 s.f1 (π j) := by
      have hs := Finset.single_le_sum (f := fun j => modifiedBonus I.size s.d0 s.f1 (π j))
        (fun j _ => (bonusFloor_nonneg _).trans
          (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)) hq
      change modifiedBonus I.size s.d0 s.f1 (π q) ≤ _ at hs
      rwa [modifiedBonus, if_neg hqD, if_neg hf, if_pos hg] at hs
    have hLoad := other_bfLoad_of_singleton I π D B t ht.1 hne
    unfold w bfWeight
    simp only [itemWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← load_eq_sum_receipts I π _ _ le_rfl]
    change 1 + (6/5) * Δ < (6/5) * bfLoad I π B + _
    dsimp [Δ]
    linarith only [hLoad,hBon]
  have hn := Finset.card_erase_add_one hD
  obtain ⟨B,hB⟩ := Finset.card_pos.mp (by omega : 0 < (s.hBins.erase D).card)
  have hsum := Finset.sum_lt_sum (fun B hB => (hp B hB).le) ⟨B,hB,hp B hB⟩
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hn' : ((s.hBins.erase D).card : ℝ) + 1 = s.hBins.card := by exact_mod_cast hn
  have he := Finset.sum_erase_add s.hBins w hD
  change _ + (6/5) * ((s.hBins.card : ℝ) - 5/2) * Δ < ∑ B ∈ s.hBins, w B
  rw [← hn']
  nlinarith only [hsum,he,hd]

/-- Recover the numerical smallness of Δ from the standard, unreserved
regular charge and the exact residue allowance. -/
theorem parity_delta_lt_sixth {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hf : s.freakyBins = ∅) (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I)
    (hResidue : (bins I π : ℝ) = (17/10) * opt I + 1/10)
    (hBase : (n : ℝ) + 1 - 1/5 ≤ ∑ B ∈ s.regularBins, bfWeight I π s.d0 s.f1 B)
    {z : Label I} (hz : s.d0 = some z) : 1/2 - I.size z < 1/6 := by
  have hCommon : s.regularBins = s.commonBins := by
    simpa [hf] using s.regular_freaky_union
  have hCard := s.classBins_card
  rw [← hCommon,hc,hH] at hCard
  have hCard' : (opt I : ℝ) + s.bigBins.card + ((n : ℝ) + 1) = bins I π := by exact_mod_cast hCard
  have hH' := s.parity_h_weight_surplus hz (by omega)
  rw [hH] at hH'
  have hSum := s.classBins_sum_weight
  rw [← hCommon] at hSum
  have hUpper := s.bins_weight_le_opt
  have hCoeff : (6/5 : ℝ) ≤ (6/5) * ((opt I : ℝ) - 5/2) := by
    have hk' : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
    linarith only [hk']
  have hMon := mul_le_mul_of_nonneg_right hCoeff (sub_nonneg.mpr (s.d0_small _ hz))
  linarith only [hBase,hCard',hH',s.bigBins_weight,hSum,hUpper,hResidue,hMon]

/-- Pay the remaining singleton loss and combine the actual retained-chain
sum with the discount from the selected row. This interface is shared by
the all-heavy branch and each light-tail budget. -/
theorem parity_finish_regular_collision {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hf : s.freakyBins = ∅) (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I)
    {z : Label I} (hz : s.d0 = some z) (E : Finset (Fin I.n))
    (hE : ∀ t ∈ E, ∃ k : Fin (n+1), finalDest I π t = s.regularChain hc k)
    (hlo : (n : ℝ) + 1 - 1/5 - (6/5) * (1/2 - I.size z) ≤
      d2RegularWeight (s.regularChain hc).toEmbedding E s.d0 s.f1)
    (hhi : (∑ t : Label I, itemWeight I.size s.d0 s.f1 t) ≤
      (17/10 : ℝ) * opt I - 1/10 + ∑ t ∈ E, modifiedBonus I.size s.d0 s.f1 (π t)) :
    bins I π ≤ (17 * opt I) / 10 := by
  have hCommon : s.regularBins = s.commonBins := by simpa [hf] using s.regular_freaky_union
  have hCard := s.classBins_card
  rw [← hCommon,hc,hH] at hCard
  have hCard' : (opt I : ℝ) + s.bigBins.card + ((n : ℝ) + 1) = bins I π := by exact_mod_cast hCard
  have hH' := s.parity_h_weight_surplus hz (by omega)
  rw [hH] at hH'
  have hCoeff : (6/5 : ℝ) ≤ (6/5) * ((opt I : ℝ) - 5/2) := by
    have hk' : (17 : ℝ) ≤ opt I := by exact_mod_cast hk
    linarith only [hk']
  have hMon := mul_le_mul_of_nonneg_right hCoeff (sub_nonneg.mpr (s.d0_small _ hz))
  have hSum := s.classBins_sum_weight
  rw [← hCommon, sum_bfWeight] at hSum
  rw [d2_weight_eq_sub_reserved _ _ _ _ hE] at hlo
  have hMap := Finset.sum_map Finset.univ (s.regularChain hc).toEmbedding (bfWeight I π s.d0 s.f1)
  rw [s.regularChain_map_univ hc] at hMap
  rw [← hMap] at hlo
  apply cap_of_regular_exception_row (bins I π) (opt I) _ _ _ hhi
  linarith only [hCard',hH',hMon,hSum,s.bigBins_weight,hlo]

/-- Actual all-heavy regular collision branch of E.3, conditional only on
its class/residue premises and on the named collision in two real 2-bins. -/
theorem parity_cap_of_regular_collision_all_heavy {n : ℕ} (hc : s.regularBins.card = n + 1)
    (hPairs : s.AdjacentClassPairs) (hf : s.freakyBins = ∅)
    (hH : s.hBins.card = opt I) (hk : 17 ≤ opt I)
    (hResidue : (bins I π : ℝ) = (17/10) * opt I + 1/10)
    (hLoad : ∀ l : Fin (n+1), 2/3 ≤ bfLoad I π (s.regularChain hc l))
    (i j : Fin n) (hij : i < j) (a c : Fin I.n)
    (ha : a ∈ receipts I π (s.regularChain hc i.succ).val I.n)
    (hc' : c ∈ receipts I π (s.regularChain hc j.succ).val I.n)
    (hTwoI : (receipts I π (s.regularChain hc i.succ).val I.n).card = 2)
    (hTwoJ : (receipts I π (s.regularChain hc j.succ).val I.n).card = 2)
    (hRow : s.assignment (π a) = s.assignment (π c))
    (hHeavy : 8/5 < ∑ t ∈ Finset.univ.filter (fun t : Label I => s.assignment t = s.assignment (π a)),
      itemWeight I.size s.d0 s.f1 t) :
    bins I π ≤ (17 * opt I) / 10 := by
  classical
  let C := (s.regularChain hc).toEmbedding
  have hTrace := s.d2Trace_empty hPairs hc
  have hPay (l : Fin n) : 1 ≤ d2EdgeCharge C ∅ s.d0 s.f1 l := by
    obtain ⟨x,y,hxy⟩ := hTrace.ordered_edges l.castSucc l.succ (by change l.val < l.val + 1; omega)
    obtain ⟨u,v,huv,hu,hv⟩ := hTrace.paid_two l
    have hu' := (Finset.mem_sdiff.mp hu).1
    have hv' := (Finset.mem_sdiff.mp hv).1
    exact charge_successor I π s.d0 s.f1 ∅ _ _ (hLoad l.castSucc)
      ⟨u,v,huv,by simpa using (Finset.mem_filter.mp hu').1,
        by simpa using (Finset.mem_filter.mp hv').1,
        (d1_medium_refusal hxy hu').1,(d1_medium_refusal hxy hv').1⟩
  have hBase : (n : ℝ) + 1 - 1/5 ≤ ∑ B ∈ s.regularBins, bfWeight I π s.d0 s.f1 B := by
    rw [← s.regularChain_map_univ hc, Finset.sum_map]
    have hs : (n : ℝ) ≤ ∑ l : Fin n, d2EdgeCharge C ∅ s.d0 s.f1 l := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun l _ => hPay l)
    have hb : 0 ≤ retainedBonus I π s.d0 s.f1 ∅ (C 0) :=
      Finset.sum_nonneg fun t _ => (bonusFloor_nonneg _).trans
        (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π t)).le)
    have he := d2_weight_eq_sub_reserved C ∅ s.d0 s.f1 (by simp)
    rw [Finset.sum_empty, sub_zero, d2_regular_weight_eq] at he
    change _ ≤ ∑ k : Fin (n+1), bfWeight I π s.d0 s.f1 (C k)
    have hLast : 2/3 ≤ bfLoad I π (C (Fin.last n)) := hLoad (Fin.last n)
    linarith only [he,hb,hs,hLast]
  obtain ⟨z,hz,_,hhi,hJoint⟩ := s.parity_regular_collision_replacement hc hPairs hH
    (fun _ hz => s.parity_delta_lt_sixth hc hf hH hk hResidue hBase hz)
    i j hij a c ha hc' hTwoI hTwoJ hRow hHeavy
  have hJoint' := hJoint 0 0 le_rfl le_rfl (by simpa using hLoad j.succ)
    (by simpa using hLoad j.castSucc)
  simp only [mul_zero, sub_zero] at hJoint'
  apply s.parity_finish_regular_collision hc hf hH hk hz {a,c} ?_ ?_ hhi
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨i.succ, Fin.ext (mem_receipts.mp ha).2.symm⟩
    · exact ⟨j.succ, Fin.ext (mem_receipts.mp hc').2.symm⟩
  · exact s.parity_collision_all_heavy_bound C hTrace hij.ne ha hc' hLoad _ hJoint'

/-- Normalization (iii) excludes collisions inside one actual 2-bin. -/
theorem parity_same_two_injective (hn : s.NormalizedClassTrace) {B : Fin (bins I π)}
    (hTwo : (receipts I π B.val I.n).card = 2) {a b : Fin I.n}
    (ha : a ∈ receipts I π B.val I.n) (hb : b ∈ receipts I π B.val I.n)
    (he : s.assignment (π a) = s.assignment (π b)) : a = b := by
  classical
  have ht : (receipts I π B.val I.n).card ≠ 1 := by rw [hTwo]; decide
  let u := binOpener I π B
  let v := binSecond I π B ht
  have huv := (binOpener_lt_binSecond I π B ht).ne
  have hPair : ({u,v} : Finset (Fin I.n)) = receipts I π B.val I.n := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨binOpener_mem I π B,
        Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase (binSecond_mem_erase I π B ht))⟩
    · rw [Finset.card_pair huv,hTwo]
  have hRows : s.assignment (π u) ≠ s.assignment (π v) := (hn.adjacentPair B ht).2
  rw [← hPair, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact (hRows he).elim
  · exact (hRows he.symm).elim
  · rfl

end ClassSelection
end BFAbsolute.DosaSgall
