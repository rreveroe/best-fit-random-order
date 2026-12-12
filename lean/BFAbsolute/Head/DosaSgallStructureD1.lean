import BFAbsolute.Head.DosaSgallStructure
import BFAbsolute.Head.DosaSgallLastWeight

/-! Actual receipt geometry for Appendix D, Lemma D.1. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

/-- A regular edge between common bins, with the actual adjacent opening
pair of the successor. With a huge opener the second refusal is exactly the
branch of the paper's definition of regularity for a common predecessor. -/
structure D1Edge (I : Instance) (π : Order I) (a b : Fin (bins I π)) (c d : Fin I.n) : Prop where
  pair : AdjacentOpeningPair I π b c d
  old : IsOpenAt I π a c
  regular : I.size (π c) ≤ 1 / 2 ∨ RefusesAt I π a d
  left_common : bfLoad I π a < 5 / 6
  right_common : bfLoad I π b < 5 / 6

/-- The paper's rank counts precisely these non-small arrivals, not all receipts. -/
noncomputable def d1Medium (I : Instance) (π : Order I) (b : Fin (bins I π)) : Finset (Fin I.n) :=
  (receipts I π b.val I.n).filter (fun j => 1 / 6 < I.size (π j))

private theorem mem_d1Medium {b : Fin (bins I π)} {j : Fin I.n} :
    j ∈ d1Medium I π b ↔ finalDest I π j = b ∧ 1 / 6 < I.size (π j) := by
  simp only [d1Medium, Finset.mem_filter, mem_receipts]
  exact ⟨fun h => ⟨Fin.ext h.1.2.symm, h.2⟩,
    fun h => ⟨⟨j.isLt, (congrArg Fin.val h.1).symm⟩, h.2⟩⟩

private theorem d1_mono (b : Fin (bins I π)) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b.val ≤ load (stateAfter I π u) b.val := by
  rw [load_eq_sum_receipts I π b.val t (htu.trans hu), load_eq_sum_receipts I π b.val u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

private theorem d1_refuses_final {a : Fin (bins I π)} {j : Fin I.n} (h : RefusesAt I π a j) :
    1 < bfLoad I π a + I.size (π j) :=
  h.trans_le (add_le_add_right (d1_mono a j.isLt.le le_rfl) _)

variable {a b : Fin (bins I π)} {c d : Fin I.n}

/-- Both normalized opening receipts of a regular successor are non-small. -/
theorem d1_opening_nonsmall (h : D1Edge I π a b c d) :
    c ∈ d1Medium I π b ∧ d ∈ d1Medium I π b := by
  have hc : 1 / 6 < I.size (π c) := by
    by_contra! hn
    have hr := d1_refuses_final (opening_pair_refuses_of_nonhuge h.pair h.old (by linarith : I.size (π c) ≤ 1 / 2)).1
    linarith [h.left_common]
  have hd : 1 / 6 < I.size (π d) := by
    have hr := d1_refuses_final (h.regular.elim (fun hc => (opening_pair_refuses_of_nonhuge h.pair h.old hc).2) id)
    linarith [h.left_common]
  exact ⟨mem_d1Medium.mpr ⟨h.pair.first_dest, hc⟩, mem_d1Medium.mpr ⟨h.pair.second_dest, hd⟩⟩

/-- The offset of every actual non-small receipt, at arrival and at final predecessor load. -/
theorem d1_medium_refusal (h : D1Edge I π a b c d) {j : Fin I.n} (hj : j ∈ d1Medium I π b) :
    RefusesAt I π a j ∧ 1 - bfLoad I π a < I.size (π j) := by
  obtain ⟨hj, hs⟩ := mem_d1Medium.mp hj
  have hr := regular_nonsmall_refused h.pair h.old h.regular hj h.right_common hs
  exact ⟨hr, by linarith [d1_refuses_final hr]⟩

private theorem d1_open_le (h : D1Edge I π a b c d) {j : Fin I.n}
    (hj : finalDest I π j = b) : c ≤ j := by
  by_contra! hn
  have hi : destAt I π j < (stateAfter I π (j.val + 1)).length := destAt_lt I π j
  have he := congrArg Fin.val hj
  change destAt I π j = b.val at he
  rw [he] at hi
  have hm := length_mono_between I π (Nat.succ_le_of_lt hn) c.isLt.le
  exact (not_le_of_gt (hi.trans_le hm)) h.pair.opens.ge

private theorem no_dust_reaches_threshold (h : D1Edge I π a b c d) {T : ℝ}
    (hinit : I.size (π c) ≤ 1 - T)
    (htotal : ∑ j ∈ d1Medium I π b, I.size (π j) ≤ T) :
    receipts I π b.val I.n = d1Medium I π b := by
  classical
  apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
  intro j hj
  by_contra hnm
  let R := (receipts I π b.val I.n).filter (fun k => I.size (π k) ≤ 1 / 6)
  have hR : R.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, le_of_not_gt (fun hs => hnm (Finset.mem_filter.mpr ⟨hj, hs⟩))⟩⟩
  let k := R.min' hR
  have hk := Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hDest : finalDest I π k = b := Fin.ext (mem_receipts.mp hk.1).2.symm
  have hck : c < k := by
    apply lt_of_le_of_ne (d1_open_le h hDest)
    intro he
    have hc := (mem_d1Medium.mp (d1_opening_nonsmall h).1).2
    rw [he] at hc
    exact (not_lt_of_ge hk.2) hc
  have hpre : load (stateAfter I π k.val) b.val ≤ T := by
    rw [load_eq_sum_receipts I π _ _ k.isLt.le]
    apply le_trans _ htotal
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (I.size_pos (π i)).le)
    intro i hi
    obtain ⟨hit, hid⟩ := mem_receipts.mp hi
    apply mem_d1Medium.mpr
    refine ⟨Fin.ext hid.symm, lt_of_not_ge (fun hs => ?_)⟩
    have him : i ∈ R := Finset.mem_filter.mpr ⟨mem_receipts.mpr ⟨i.isLt, hid⟩, hs⟩
    exact (not_le_of_gt hit) (Finset.min'_le R i him)
  have hr := (d1_medium_refusal h (d1_opening_nonsmall h).1).1
  unfold RefusesAt at hr
  have hm := d1_mono a hck.le k.isLt.le
  have hOld : IsOpenAt I π a k := h.old.trans_le (length_mono_between I π hck.le k.isLt.le)
  have hmax := small_receipt_max_common hOld h.left_common hk.2
  rw [hDest] at hmax
  linarith

/-- The D.1 dust barrier extracted from the actual clock: an opener of at most
one quarter raises the predecessor above three quarters. If the entire medium
mass is at most three quarters, even the first small receipt is impossible. -/
theorem d1_no_dust_of_medium_mass (h : D1Edge I π a b c d)
    (hc : I.size (π c) ≤ 1 / 4) (hm : ∑ j ∈ d1Medium I π b, I.size (π j) ≤ 3 / 4) :
    receipts I π b.val I.n = d1Medium I π b :=
  no_dust_reaches_threshold h (by linarith : I.size (π c) ≤ 1 - (3 / 4 : ℝ)) hm

/-- D.1(A): besides the actual large medium receipt, an actual distinct
medium receipt is refused by the predecessor. -/
theorem d1_large_witness (h : D1Edge I π a b c d) {j : Fin I.n}
    (hj : finalDest I π j = b) (hsize : 1 / 3 ≤ I.size (π j)) :
    j ∈ d1Medium I π b ∧ ∃ k ∈ d1Medium I π b, j ≠ k ∧ RefusesAt I π a k := by
  refine ⟨mem_d1Medium.mpr ⟨hj, by linarith⟩, ?_⟩
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall h
  by_cases hjc : j = c
  · refine ⟨d, hd, ?_, (d1_medium_refusal h hd).1⟩
    intro he
    have ha := h.pair.adjacent
    rw [← hjc, ← he] at ha
    omega
  · exact ⟨c, hc, hjc, (d1_medium_refusal h hc).1⟩

/-- D.1 rank two must contain a one-third item. If both medium receipts
were smaller, their whole mass would be less than two thirds, whereas
at the opening pair at least one of predecessor and successor reaches two thirds. -/
theorem d1_rank_two_large (h : D1Edge I π a b c d)
    (hrank : (d1Medium I π b).card = 2) (hload : 2 / 3 ≤ bfLoad I π b) :
    ∃ j ∈ d1Medium I π b, 1 / 3 ≤ I.size (π j) := by
  classical
  by_contra! hn
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall h
  have hcd : c ≠ d := by intro he; have ha := h.pair.adjacent; rw [he] at ha; omega
  have hpair : ({c, d} : Finset (Fin I.n)) = d1Medium I π b := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩)
    rw [hrank, Finset.card_pair hcd]
  have hmass : ∑ j ∈ d1Medium I π b, I.size (π j) < 2 / 3 := by
    rw [← hpair, Finset.sum_pair hcd]
    linarith [hn c hc, hn d hd]
  -- The opening pair is fixed: after the first opener the predecessor is
  -- already strictly above two thirds, so the first dust would prefer it.
  have heq := no_dust_reaches_threshold h (by linarith [hn c hc] : I.size (π c) ≤ 1 - (2 / 3 : ℝ)) hmass.le
  have hf : bfLoad I π b = ∑ j ∈ d1Medium I π b, I.size (π j) := by
    rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl, heq]
  linarith

/-- D.1(B): among exactly three non-small receipts there is one qualifying
for the offset bonus. The other two can be chosen as separate refusals via
`d1_medium_refusal`. -/
theorem d1_rank_three_offset (h : D1Edge I π a b c d) {x : ℝ}
    (hx : x ≤ 1 / 12) (hrank : (d1Medium I π b).card = 3)
    (hload : 2 / 3 + x ≤ bfLoad I π b) :
    ∃ j ∈ d1Medium I π b, 1 / 6 + x ≤ I.size (π j) := by
  classical
  by_contra! hn
  obtain ⟨u, v, w, huv, huw, hvw, he⟩ := Finset.card_eq_three.mp hrank
  have hu : u ∈ d1Medium I π b := by simp [he]
  have hv : v ∈ d1Medium I π b := by simp [he]
  have hw : w ∈ d1Medium I π b := by simp [he]
  have hmass : ∑ j ∈ d1Medium I π b, I.size (π j) < 2 / 3 + x := by
    rw [he, Finset.sum_insert (by simp [huv, huw] : u ∉ ({v, w} : Finset (Fin I.n))), Finset.sum_pair hvw]
    linarith [hn u hu, hn v hv, hn w hw]
  have heq := d1_no_dust_of_medium_mass h
    (by linarith [hn c (d1_opening_nonsmall h).1]) (by linarith)
  have hf : bfLoad I π b = ∑ j ∈ d1Medium I π b, I.size (π j) := by
    rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl, heq]
  linarith

/-- D.1(C): a real pair of distinct qualifying receipts exists in any rank-four
successor. If every pair were too light, the opener would be below a quarter
and the medium mass below three quarters, excluding all dust. -/
theorem d1_rank_four_pair (h : D1Edge I π a b c d) {x : ℝ}
    (hx : x ≤ 1 / 12) (hrank : (d1Medium I π b).card = 4)
    (hload : 2 / 3 + x ≤ bfLoad I π b) :
    ∃ j ∈ d1Medium I π b, ∃ k ∈ d1Medium I π b,
      j ≠ k ∧ 1 / 3 + x / 2 ≤ I.size (π j) + I.size (π k) := by
  classical
  by_contra! hn
  obtain ⟨u, v, w, z, huv, huw, huz, hvw, hvz, hwz, he⟩ := Finset.card_eq_four.mp hrank
  have hu : u ∈ d1Medium I π b := by simp [he]
  have hv : v ∈ d1Medium I π b := by simp [he]
  have hw : w ∈ d1Medium I π b := by simp [he]
  have hz : z ∈ d1Medium I π b := by simp [he]
  have hmass : ∑ j ∈ d1Medium I π b, I.size (π j) < 2 / 3 + x := by
    rw [he, Finset.sum_insert (by simp [huv, huw, huz] : u ∉ ({v, w, z} : Finset (Fin I.n))),
      Finset.sum_insert (by simp [hvw, hvz] : v ∉ ({w, z} : Finset (Fin I.n))), Finset.sum_pair hwz]
    linarith [hn u hu v hv huv, hn w hw z hz hwz]
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall h
  have hcd : c ≠ d := by intro eq; have ha := h.pair.adjacent; rw [eq] at ha; omega
  have hcsmall := hn c hc d hd hcd
  have heq := d1_no_dust_of_medium_mass h (by linarith [(mem_d1Medium.mp hd).2]) (by linarith)
  have hf : bfLoad I π b = ∑ j ∈ d1Medium I π b, I.size (π j) := by
    rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl, heq]
  linarith

/-- The earlier-bin half of Lemma 4.4(iv), in the common/common geometry
needed by D.1. `b` is now the light terminal regular bin: its actual opening
pair forces the predecessor past the compensating offset. -/
theorem d1_prior_load_from_light (h : D1Edge I π a b c d) {x : ℝ}
    (hlight : bfLoad I π b = 2 / 3 - 2 * x) : 2 / 3 + x < bfLoad I π a := by
  have hcd : c ≠ d := by intro he; have ha := h.pair.adjacent; rw [he] at ha; omega
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall h
  have hr := (d1_medium_refusal h hc).2
  have hs := (d1_medium_refusal h hd).2
  have hsub : ({c, d} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hc).1,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hd).1⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub
    (fun j _ _ => (I.size_pos (π j)).le)
  rw [Finset.sum_pair hcd, ← load_eq_sum_receipts I π b.val I.n le_rfl] at hsum
  change _ ≤ bfLoad I π b at hsum
  linarith

private theorem d1_paid_mem {E : Finset (Fin I.n)}
    (hE : Disjoint (d1Medium I π b) E) {i : Fin I.n} (hi : i ∈ d1Medium I π b) :
    i ∈ receipts I π b.val I.n \ E :=
  Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1, fun he => Finset.disjoint_left.mp hE hi he⟩

/-- D.1(A) on actual receipts, including the paid-set restriction. The
predecessor's compensating load may be supplied by `d1_prior_load_from_light`. -/
theorem d1_caseA_charge (h : D1Edge I π a b c d) {E : Finset (Fin I.n)}
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x) (hload : 2 / 3 + x ≤ bfLoad I π a)
    (hE : Disjoint (d1Medium I π b) E) {j : Fin I.n} (hj : finalDest I π j = b)
    (hsize : 1 / 3 ≤ I.size (π j)) :
    1 + (3 / 5) * x ≤ (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b := by
  let y := (5 / 6 : ℝ) - bfLoad I π a
  have hy : 0 ≤ y := sub_nonneg.mpr h.left_common.le
  have hleft : 5 / 6 - y = bfLoad I π a := by dsimp [y]; ring
  have hxy : x + y ≤ 1 / 6 := by linarith
  obtain ⟨hj', k, hk, hjk, hR⟩ := d1_large_witness h hj hsize
  have hk' : 1 / 6 + y ≤ I.size (π k) := by linarith [d1_refuses_final hR]
  have hs := last_charge_paid_pair (fun j => I.size (π j)) (fun j => modifiedBonus I.size d₀ f₁ (π j))
    (receipts I π b.val I.n \ E) j k (d1_paid_mem hE hj') (d1_paid_mem hE hk) hjk
    (fun i _ => bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le) hx hy hxy hsize hk'
  simpa only [hleft, retainedBonus] using hs

/-- D.1(B) with distinct paid positions: the offset witness and two other
actual predecessor refusals. The only exclusion premise is on non-small
receipts; exceptional small receipts do not affect these witnesses. -/
theorem d1_rank_three_paid_witnesses (h : D1Edge I π a b c d) {E : Finset (Fin I.n)} {x : ℝ}
    (hx : x ≤ 1 / 12) (hrank : (d1Medium I π b).card = 3)
    (hload : 2 / 3 + x ≤ bfLoad I π b) (hE : Disjoint (d1Medium I π b) E) :
    ∃ u ∈ receipts I π b.val I.n \ E, ∃ v ∈ receipts I π b.val I.n \ E,
      ∃ w ∈ receipts I π b.val I.n \ E, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        RefusesAt I π a u ∧ RefusesAt I π a v ∧ 1 / 6 + x ≤ I.size (π w) := by
  obtain ⟨w, hw, hxw⟩ := d1_rank_three_offset h hx hrank hload
  have hc : ((d1Medium I π b).erase w).card = 2 := by
    have he := Finset.card_erase_add_one hw
    omega
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp hc
  have hu : u ∈ (d1Medium I π b).erase w := by simp [he]
  have hv : v ∈ (d1Medium I π b).erase w := by simp [he]
  obtain ⟨huw, hu⟩ := Finset.mem_erase.mp hu
  obtain ⟨hvw, hv⟩ := Finset.mem_erase.mp hv
  exact ⟨u, d1_paid_mem hE hu, v, d1_paid_mem hE hv, w, d1_paid_mem hE hw,
    huv, huw, hvw, (d1_medium_refusal h hu).1, (d1_medium_refusal h hv).1, hxw⟩

/-- D.1(C) with four distinct paid positions. The two refusal witnesses
are the complement of the qualifying pair among the actual medium receipts. -/
theorem d1_rank_four_paid_witnesses (h : D1Edge I π a b c d) {E : Finset (Fin I.n)} {x : ℝ}
    (hx : x ≤ 1 / 12) (hrank : (d1Medium I π b).card = 4)
    (hload : 2 / 3 + x ≤ bfLoad I π b) (hE : Disjoint (d1Medium I π b) E) :
    ∃ u ∈ receipts I π b.val I.n \ E, ∃ v ∈ receipts I π b.val I.n \ E,
      ∃ w ∈ receipts I π b.val I.n \ E, ∃ z ∈ receipts I π b.val I.n \ E,
        u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z ∧
        RefusesAt I π a u ∧ RefusesAt I π a v ∧
        1 / 6 < I.size (π w) ∧ I.size (π w) < 1 / 3 ∧
        1 / 6 < I.size (π z) ∧ I.size (π z) < 1 / 3 ∧
        1 / 3 + x / 2 ≤ I.size (π w) + I.size (π z) := by
  obtain ⟨w, hw, z, hz, hwz, hxwz⟩ := d1_rank_four_pair h hx hrank hload
  have hz' : z ∈ (d1Medium I π b).erase w := Finset.mem_erase.mpr ⟨hwz.symm, hz⟩
  have hc : (((d1Medium I π b).erase w).erase z).card = 2 := by
    have he := Finset.card_erase_add_one hw
    have he' := Finset.card_erase_add_one hz'
    omega
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp hc
  have hu : u ∈ ((d1Medium I π b).erase w).erase z := by simp [he]
  have hv : v ∈ ((d1Medium I π b).erase w).erase z := by simp [he]
  obtain ⟨huz, huw, hu⟩ := Finset.mem_erase.mp hu |>.imp_right Finset.mem_erase.mp
  obtain ⟨hvz, hvw, hv⟩ := Finset.mem_erase.mp hv |>.imp_right Finset.mem_erase.mp
  have hsub : ({u, v, w, z} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n := by
    simp [Finset.insert_subset_iff, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1,
      (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hz).1]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub
    (fun j _ _ => (I.size_pos (π j)).le)
  rw [Finset.sum_insert (by simp [huv, huw, huz] : u ∉ ({v, w, z} : Finset (Fin I.n))),
    Finset.sum_insert (by simp [hvw, hvz] : v ∉ ({w, z} : Finset (Fin I.n))), Finset.sum_pair hwz,
    ← load_eq_sum_receipts I π b.val I.n le_rfl] at hsum
  change _ ≤ bfLoad I π b at hsum
  have hl := h.right_common
  have hsu := (mem_d1Medium.mp hu).2
  have hsv := (mem_d1Medium.mp hv).2
  have hsw := (mem_d1Medium.mp hw).2
  have hsz := (mem_d1Medium.mp hz).2
  exact ⟨u, d1_paid_mem hE hu, v, d1_paid_mem hE hv, w, d1_paid_mem hE hw, z, d1_paid_mem hE hz,
    huv, huw, huz, hvw, hvz, hwz, (d1_medium_refusal h hu).1, (d1_medium_refusal h hv).1,
    hsw, by linarith, hsz, by linarith, hxwz⟩

private theorem d1_bonus_subset (d₀ f₁ : Option (Label I)) {E T : Finset (Fin I.n)}
    (hT : T ⊆ receipts I π b.val I.n \ E) :
    (∑ j ∈ T, modifiedBonus I.size d₀ f₁ (π j)) ≤ retainedBonus I π d₀ f₁ E b :=
  Finset.sum_le_sum_of_subset_of_nonneg hT (fun j _ _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))

/-- The certified D.1(B) charge on an actual paid rank-three edge. -/
theorem d1_caseB_charge (h : D1Edge I π a b c d) {E : Finset (Fin I.n)}
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hleft : 2 / 3 + x ≤ bfLoad I π a) (hright : 2 / 3 + x ≤ bfLoad I π b)
    (hrank : (d1Medium I π b).card = 3) (hE : Disjoint (d1Medium I π b) E) :
    1 + (3 / 5) * x ≤ (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b := by
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw, huR, hvR, hsw⟩ :=
    d1_rank_three_paid_witnesses h hx' hrank hright hE
  let y := (5 / 6 : ℝ) - bfLoad I π a
  have hy : 0 ≤ y := sub_nonneg.mpr h.left_common.le
  have hL : 5 / 6 - y = bfLoad I π a := by dsimp [y]; ring
  have hxy : x + y ≤ 1 / 6 := by linarith
  have hu' : 1 / 6 + y ≤ I.size (π u) := by linarith [d1_refuses_final huR]
  have hv' : 1 / 6 + y ≤ I.size (π v) := by linarith [d1_refuses_final hvR]
  have hb (i : Fin I.n) : bonusFloor (I.size (π i)) ≤ modifiedBonus I.size d₀ f₁ (π i) :=
    bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le
  have hcharge := last_weight_charge_three hx hy hxy hu' hv' hsw (hb u) (hb v) (hb w)
  have hsub : ({u, v, w} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n \ E := by
    simp [Finset.insert_subset_iff, hu, hv, hw]
  have hsum := d1_bonus_subset d₀ f₁ hsub
  rw [Finset.sum_insert (by simp [huv, huw] : u ∉ ({v, w} : Finset (Fin I.n))), Finset.sum_pair hvw] at hsum
  linarith

/-- The certified D.1(C) charge on an actual paid rank-four edge. -/
theorem d1_caseC_charge (h : D1Edge I π a b c d) {E : Finset (Fin I.n)}
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hleft : 2 / 3 + x ≤ bfLoad I π a) (hright : 2 / 3 + x ≤ bfLoad I π b)
    (hrank : (d1Medium I π b).card = 4) (hE : Disjoint (d1Medium I π b) E) :
    1 + (3 / 10) * x ≤ (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b := by
  obtain ⟨u, hu, v, hv, w, hw, z, hz, huv, huw, huz, hvw, hvz, hwz, huR, hvR, hsw, hw', hsz, hz', hp⟩ :=
    d1_rank_four_paid_witnesses h hx' hrank hright hE
  let y := (5 / 6 : ℝ) - bfLoad I π a
  have hy : 0 ≤ y := sub_nonneg.mpr h.left_common.le
  have hL : 5 / 6 - y = bfLoad I π a := by dsimp [y]; ring
  have hxy : x + y ≤ 1 / 6 := by linarith
  have hu' : 1 / 6 + y ≤ I.size (π u) := by linarith [d1_refuses_final huR]
  have hv' : 1 / 6 + y ≤ I.size (π v) := by linarith [d1_refuses_final hvR]
  have hb (i : Fin I.n) : bonusFloor (I.size (π i)) ≤ modifiedBonus I.size d₀ f₁ (π i) :=
    bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π i)).le
  have hcharge := last_weight_charge_four hx hy hxy hu' hv' hsw.le hw'.le hsz.le hz'.le hp
    (hb u) (hb v) (hb w) (hb z)
  have hsub : ({u, v, w, z} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n \ E := by
    simp [Finset.insert_subset_iff, hu, hv, hw, hz]
  have hsum := d1_bonus_subset d₀ f₁ hsub
  rw [Finset.sum_insert (by simp [huv, huw, huz] : u ∉ ({v, w, z} : Finset (Fin I.n))),
    Finset.sum_insert (by simp [hvw, hvz] : v ∉ ({w, z} : Finset (Fin I.n))), Finset.sum_pair hwz] at hsum
  linarith

/-- Lemma D.1 on an actual edge of common bins. The load hypotheses for both
ends follow by applying `d1_prior_load_from_light` to the same terminal bin. -/
theorem d1_actual_charge (h : D1Edge I π a b c d) {E : Finset (Fin I.n)}
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hleft : 2 / 3 + x ≤ bfLoad I π a) (hright : 2 / 3 + x ≤ bfLoad I π b)
    (hE : Disjoint (d1Medium I π b) E) :
    let r := (d1Medium I π b).card
    ((r = 2 ∨ r = 3) → 1 + (3 / 5) * x ≤ (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b) ∧
    (r = 4 → 1 + (3 / 10) * x ≤ (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b) := by
  dsimp only
  refine ⟨?_, fun hr => d1_caseC_charge h d₀ f₁ hx hx' hleft hright hr hE⟩
  rintro (hr | hr)
  · obtain ⟨j, hj, hs⟩ := d1_rank_two_large h hr (by linarith)
    exact d1_caseA_charge h d₀ f₁ hx hleft hE (mem_d1Medium.mp hj).1 hs
  · exact d1_caseB_charge h d₀ f₁ hx hx' hleft hright hr hE

/-- A regular common successor has rank two, three or four: the actual
opening pair gives the lower bound and the common load gives the upper bound. -/
theorem d1_rank_cases (h : D1Edge I π a b c d) :
    let r := (d1Medium I π b).card
    r = 2 ∨ r = 3 ∨ r = 4 := by
  let R := d1Medium I π b
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall h
  have hcd : c ≠ d := by intro eq; have ha := h.pair.adjacent; rw [eq] at ha; omega
  have hpair : ({c, d} : Finset (Fin I.n)) ⊆ R :=
    Finset.insert_subset_iff.mpr ⟨hc, Finset.singleton_subset_iff.mpr hd⟩
  have hlo := Finset.card_le_card hpair
  rw [Finset.card_pair hcd] at hlo
  have hsum : (R.card : ℝ) * (1 / 6) ≤ bfLoad I π b := by
    calc
      _ = ∑ _ ∈ R, (1 / 6 : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ R, I.size (π j) := Finset.sum_le_sum fun j hj => (mem_d1Medium.mp hj).2.le
      _ ≤ bfLoad I π b := by
        rw [bfLoad, load_eq_sum_receipts I π b.val I.n le_rfl]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => (I.size_pos (π j)).le)
  have hhi : R.card < 5 := by
    exact_mod_cast (show (R.card : ℝ) < 5 by linarith [h.right_common])
  change R.card = 2 ∨ R.card = 3 ∨ R.card = 4
  omega

/-- Light-terminal form of D.1. Both ends precede the same actual light
regular bin, and all witnesses are drawn from the successor's paid receipts. -/
theorem d1_charge_of_light_terminal (h : D1Edge I π a b c d)
    {last : Fin (bins I π)} {cl dl : Fin I.n}
    (ha : D1Edge I π a last cl dl) (hb : D1Edge I π b last cl dl)
    {E : Finset (Fin I.n)} (d₀ f₁ : Option (Label I)) {x : ℝ}
    (hx : 0 ≤ x) (hhalf : 1 / 2 ≤ bfLoad I π last)
    (hlight : bfLoad I π last = 2 / 3 - 2 * x) (hE : Disjoint (d1Medium I π b) E) :
    1 + (if (d1Medium I π b).card = 4 then (3 / 10 : ℝ) else 3 / 5) * x ≤
      (6 / 5) * bfLoad I π a + retainedBonus I π d₀ f₁ E b := by
  have hcharge := d1_actual_charge h d₀ f₁ hx (by linarith)
    (d1_prior_load_from_light ha hlight).le (d1_prior_load_from_light hb hlight).le hE
  by_cases h4 : (d1Medium I π b).card = 4
  · simpa only [if_pos h4] using hcharge.2 h4
  · have hr := d1_rank_cases h
    dsimp only at hr
    have hr' := hr.elim Or.inl (fun hh => hh.elim Or.inr (fun hh => (h4 hh).elim))
    simpa only [if_neg h4] using hcharge.1 hr'

end BFAbsolute.DosaSgall
