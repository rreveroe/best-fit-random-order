import BFAbsolute.Cut.Receipts

/-! The local light-bin facts of the rank-window argument, on a fixed actual prefix. -/

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

private theorem prefix_load_mono (b : ℕ) {u t : ℕ} (hut : u ≤ t) (ht : t ≤ I.n) :
    load (stateAfter I π u) b ≤ load (stateAfter I π t) b := by
  rw [load_eq_sum_receipts I π b u (hut.trans ht), load_eq_sum_receipts I π b t ht]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_receipts.mpr ⟨(mem_receipts.mp hi).1.trans_le hut, (mem_receipts.mp hi).2⟩)
    (fun i _ _ => (I.size_pos (π i)).le)

private theorem dest_le_prefix_length (j : Fin I.n) :
    destAt I π j ≤ (stateAfter I π j.val).length := by
  let s := stateAfter I π j.val
  let x := I.size (π j)
  change ((target s x).map Fin.val).getD s.length ≤ s.length
  cases h : target s x with
  | none => simp [h]
  | some d => simpa [h] using d.isLt.le

private theorem fit_load_le_preLoad (j : Fin I.n) (b : ℕ)
    (hb : b < (stateAfter I π j.val).length)
    (hfit : load (stateAfter I π j.val) b + I.size (π j) ≤ 1) :
    load (stateAfter I π j.val) b ≤ preLoad I π j := by
  let s := stateAfter I π j.val
  let x := I.size (π j)
  let a : Fin s.length := ⟨b, hb⟩
  have ha : s.get a + x ≤ 1 := by
    rw [← load_eq_get s a]
    exact hfit
  cases h : target s x with
  | none => exact ((not_lt_of_ge ha) ((target_eq_none_iff s x).mp h a)).elim
  | some d =>
    have hd : destAt I π j = d.val := by
      change ((target s x).map Fin.val).getD s.length = d.val
      simp [h]
    rw [preLoad, hd, load_eq_get s d, load_eq_get s a]
    exact ((target_eq_some_iff s x d).mp h).2.1 a ha

/-- For two light bins in opening order, the first actual receipt of the later
bin is nonordinary. If that receipt is marked and the later bin is now above
half, its second actual receipt is also nonordinary. The two receipts each
refuse the earlier bin at their own arrival clocks. -/
theorem light_opening_shape {t b c : ℕ} (ht : t ≤ I.n) (hbc : b < c)
    (hc : c < (stateAfter I π t).length)
    (hbLight : load (stateAfter I π t) b ≤ 3 / 4)
    (_hcLight : load (stateAfter I π t) c ≤ 3 / 4) :
    ∃ j ∈ receipts I π c t,
      (∀ i ∈ receipts I π c t, j ≤ i) ∧
      1 / 4 < I.size (π j) ∧
      1 < load (stateAfter I π j.val) b + I.size (π j) ∧
      (I.size (π j) ≤ 1 / 2 → 1 / 2 < load (stateAfter I π t) c →
        ∃ k ∈ receipts I π c t,
          j < k ∧ (∀ i ∈ receipts I π c t, i ≠ j → k ≤ i) ∧
          preLoad I π k = I.size (π j) ∧
          1 / 4 < I.size (π k) ∧
          1 < load (stateAfter I π k.val) b + I.size (π k)) := by
  classical
  let R := receipts I π c t
  have hR : R.Nonempty := by
    by_contra hn
    have hp := load_pos_of_lt I π t c hc
    rw [load_eq_sum_receipts I π c t ht] at hp
    change 0 < ∑ i ∈ R, I.size (π i) at hp
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hp
    exact (lt_irrefl 0) hp
  let j := R.min' hR
  have hj : j ∈ R := Finset.min'_mem R hR
  have hmin (i : Fin I.n) (hi : i ∈ R) : j ≤ i := Finset.min'_le R i hi
  obtain ⟨hjt, hjc⟩ := mem_receipts.mp (show j ∈ receipts I π c t from hj)
  have hzero : load (stateAfter I π j.val) c = 0 := by
    have he : receipts I π c j.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hij, hic⟩ := mem_receipts.mp hi
      exact (not_lt_of_ge (hmin i (mem_receipts.mpr ⟨hij.trans hjt, hic⟩))) hij
    rw [load_eq_sum_receipts I π c j.val j.isLt.le, he, Finset.sum_empty]
  have hclen : c = (stateAfter I π j.val).length := by
    apply le_antisymm
    · rw [hjc]
      exact dest_le_prefix_length (π := π) j
    · apply le_of_not_gt
      intro h
      have hp := load_pos_of_lt I π j.val c h
      rw [hzero] at hp
      exact (lt_irrefl 0) hp
  have hbopen : b < (stateAfter I π j.val).length := hbc.trans_le hclen.le
  have hjlow : preLoad I π j ≤ 1 / 2 := by
    rw [preLoad, ← hjc, hzero]
    norm_num
  have hjref : 1 < load (stateAfter I π j.val) b + I.size (π j) := by
    rw [load_eq_get _ ⟨b, hbopen⟩]
    exact low_destination_rejected_elsewhere I π j hjlow ⟨b, hbopen⟩ (by
      change b ≠ destAt I π j
      intro he
      exact hbc.ne (he.trans hjc.symm))
  have hjbig : 1 / 4 < I.size (π j) := by
    have hm := prefix_load_mono (I := I) (π := π) b hjt.le ht
    linarith only [hjref, hm, hbLight]
  refine ⟨j, hj, hmin, hjbig, hjref, ?_⟩
  intro hjhalf hcheavy
  let S := R.erase j
  have hS : S.Nonempty := by
    by_contra hn
    have hRj : R = {j} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hij
        have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, hi⟩
        exact hn ⟨i, hiS⟩
      · rintro rfl
        exact hj
    rw [load_eq_sum_receipts I π c t ht] at hcheavy
    change 1 / 2 < ∑ i ∈ R, I.size (π i) at hcheavy
    rw [hRj, Finset.sum_singleton] at hcheavy
    exact (not_lt_of_ge hjhalf) hcheavy
  let k := S.min' hS
  have hkS : k ∈ S := Finset.min'_mem S hS
  have hk : k ∈ R := (Finset.mem_erase.mp hkS).2
  have hjk : j < k := lt_of_le_of_ne (hmin k hk) (Finset.mem_erase.mp hkS).1.symm
  have hkmin (i : Fin I.n) (hi : i ∈ R) (hij : i ≠ j) : k ≤ i :=
    Finset.min'_le S i (Finset.mem_erase.mpr ⟨hij, hi⟩)
  obtain ⟨hkt, hkc⟩ := mem_receipts.mp (show k ∈ receipts I π c t from hk)
  have hbefore : receipts I π c k.val = {j} := by
    ext i
    rw [mem_receipts, Finset.mem_singleton]
    constructor
    · rintro ⟨hik, hic⟩
      by_contra hij
      exact (not_lt_of_ge (hkmin i (mem_receipts.mpr ⟨hik.trans hkt, hic⟩) hij)) hik
    · rintro rfl
      exact ⟨hjk, hjc⟩
  have hkpre : preLoad I π k = I.size (π j) := by
    rw [preLoad, ← hkc, load_eq_sum_receipts I π c k.val k.isLt.le, hbefore, Finset.sum_singleton]
  have hbk : b < (stateAfter I π k.val).length :=
    hbopen.trans_le (length_mono_between I π hjk.le k.isLt.le)
  have hkref : 1 < load (stateAfter I π k.val) b + I.size (π k) := by
    rw [load_eq_get _ ⟨b, hbk⟩]
    apply low_destination_rejected_elsewhere I π k (hkpre.trans_le hjhalf) ⟨b, hbk⟩
    change b ≠ destAt I π k
    intro he
    exact hbc.ne (he.trans hkc.symm)
  have hkbig : 1 / 4 < I.size (π k) := by
    have hm := prefix_load_mono (I := I) (π := π) b hkt.le ht
    linarith only [hkref, hm, hbLight]
  exact ⟨k, hk, hjk, hkmin, hkpre, hkbig, hkref⟩

/-- An ordinary receipt crosses `q` strictly upwards in the actual prefix. -/
def DustCrosses (I : Instance) (π : Order I) (t : ℕ) (q : ℝ) (b : ℕ) : Prop :=
  ∃ j ∈ receipts I π b t, I.size (π j) ≤ 1 / 4 ∧ preLoad I π j ≤ q ∧
    q < load (stateAfter I π (j.val + 1)) b

/-- At a fixed prefix, at most one light bin crosses the fixed threshold by
an ordinary receipt. The earlier crossing bin is still present, fits the later
item, and is strictly fuller than the later destination before that arrival. -/
theorem dust_crossing_unique {t b c : ℕ} {q : ℝ} (ht : t ≤ I.n) (_hq : 1 / 2 ≤ q)
    (hbLight : load (stateAfter I π t) b ≤ 3 / 4)
    (hcLight : load (stateAfter I π t) c ≤ 3 / 4)
    (hb : DustCrosses I π t q b) (hc : DustCrosses I π t q c) : b = c := by
  obtain ⟨j, hj, hjDust, hjLow, hjHigh⟩ := hb
  obtain ⟨k, hk, hkDust, hkLow, hkHigh⟩ := hc
  obtain ⟨hjt, hjb⟩ := mem_receipts.mp hj
  obtain ⟨hkt, hkc⟩ := mem_receipts.mp hk
  have cannot_cross_later {a : ℕ} {i l : Fin I.n}
      (hil : i < l) (hia : a = destAt I π i) (hlt : l.val < t)
      (haLight : load (stateAfter I π t) a ≤ 3 / 4)
      (hiHigh : q < load (stateAfter I π (i.val + 1)) a)
      (hlDust : I.size (π l) ≤ 1 / 4) (hlLow : preLoad I π l ≤ q) : False := by
    have hil' : i.val + 1 ≤ l.val := Nat.succ_le_of_lt hil
    have ha : a < (stateAfter I π l.val).length := by
      have hiopen := destAt_lt I π i
      rw [← hia] at hiopen
      exact hiopen.trans_le (length_mono_between I π hil' l.isLt.le)
    have hhigh := hiHigh.trans_le (prefix_load_mono (I := I) (π := π) a hil' l.isLt.le)
    have hlight := (prefix_load_mono (I := I) (π := π) a hlt.le ht).trans haLight
    have hfit : load (stateAfter I π l.val) a + I.size (π l) ≤ 1 := by
      linarith only [hlight, hlDust]
    exact (not_lt_of_ge ((fit_load_le_preLoad l a ha hfit).trans hlLow)) hhigh
  rcases lt_trichotomy j k with hjk | heq | hkj
  · exact (cannot_cross_later hjk hjb hkt hbLight hjHigh hkDust hkLow).elim
  · subst k
    exact hjb.trans hkc.symm
  · exact (cannot_cross_later hkj hkc hjt hcLight hkHigh hjDust hjLow).elim

private theorem dust_crosses_after {u t c : ℕ} {q : ℝ} (ht : t ≤ I.n)
    (hu : u ≤ t) (hbelow : load (stateAfter I π u) c ≤ q)
    (habove : q < load (stateAfter I π t) c)
    (hdust : ∀ j ∈ receipts I π c t, u ≤ j.val → I.size (π j) ≤ 1 / 4) :
    DustCrosses I π t q c := by
  classical
  let P (s : ℕ) := q < load (stateAfter I π s) c
  have hex : ∃ s, P s := ⟨t, habove⟩
  let v := Nat.find hex
  have hvt : v ≤ t := Nat.find_min' hex (show P t from habove)
  have hv : q < load (stateAfter I π v) c := Nat.find_spec hex
  have huv : u < v := by
    apply lt_of_not_ge
    intro hvu
    exact (not_lt_of_ge ((prefix_load_mono (I := I) (π := π) c hvu (hu.trans ht)).trans hbelow)) hv
  let j : Fin I.n := ⟨v - 1, by omega⟩
  have hnext : j.val + 1 = v := by
    change v - 1 + 1 = v
    omega
  have hjt : j.val < t := by omega
  have huj : u ≤ j.val := by omega
  have hpre : load (stateAfter I π j.val) c ≤ q := by
    apply le_of_not_gt
    exact Nat.find_min hex (show j.val < v by omega)
  have hpost : q < load (stateAfter I π (j.val + 1)) c := by
    rwa [hnext]
  have hjc : c = destAt I π j := by
    by_contra hne
    rw [load_succ, if_neg hne, add_zero] at hpost
    exact (not_lt_of_ge hpre) hpost
  have hj : j ∈ receipts I π c t := mem_receipts.mpr ⟨hjt, hjc⟩
  exact ⟨j, hj, hdust j hj huj, by rwa [preLoad, ← hjc], hpost⟩

/-- A light bin after an earlier light bin has either an ordinary crossing of
`q`, or an opening core that already exceeds `q`: one large receipt or two
marked receipts. Every receipt after that core is ordinary. -/
theorem light_core_or_crosses {t b c : ℕ} {q : ℝ} (ht : t ≤ I.n) (hbc : b < c)
    (hbLight : load (stateAfter I π t) b ≤ 3 / 4)
    (hcLight : load (stateAfter I π t) c ≤ 3 / 4)
    (hq : 1 / 2 ≤ q) (habove : q < load (stateAfter I π t) c) :
    DustCrosses I π t q c ∨
      (∃ u ∈ receipts I π c t, 1 / 2 < I.size (π u) ∧ q < I.size (π u)) ∨
      (∃ u ∈ receipts I π c t, ∃ v ∈ receipts I π c t, u ≠ v ∧
        1 / 4 < I.size (π u) ∧ I.size (π u) ≤ 1 / 2 ∧
        1 / 4 < I.size (π v) ∧ I.size (π v) ≤ 1 / 2 ∧
        q < I.size (π u) + I.size (π v)) := by
  classical
  have hc : c < (stateAfter I π t).length := by
    by_contra! h
    have hz := load_eq_zero_of_ge (stateAfter I π t) h
    linarith only [hq, habove, hz]
  have hbound (S : Finset (Fin I.n)) (hS : S ⊆ receipts I π c t) :
      (∑ i ∈ S, I.size (π i)) ≤ 3 / 4 := by
    rw [load_eq_sum_receipts I π c t ht] at hcLight
    exact (Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun i _ _ => (I.size_pos (π i)).le)).trans hcLight
  obtain ⟨u, hu, huFirst, huBig, _, hsecond⟩ := light_opening_shape ht hbc hc hbLight hcLight
  obtain ⟨hut, hud⟩ := mem_receipts.mp hu
  by_cases huHalf : 1 / 2 < I.size (π u)
  · by_cases huAbove : q < I.size (π u)
    · exact Or.inr (Or.inl ⟨u, hu, huHalf, huAbove⟩)
    left
    have hsingle : receipts I π c (u.val + 1) = {u} := by
      ext i
      rw [mem_receipts, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hd⟩
        have hiR : i ∈ receipts I π c t := mem_receipts.mpr ⟨by omega, hd⟩
        exact le_antisymm (show i ≤ u from Nat.le_of_lt_succ hi) (huFirst i hiR)
      · rintro rfl
        exact ⟨Nat.lt_succ_self _, hud⟩
    have hpost : load (stateAfter I π (u.val + 1)) c = I.size (π u) := by
      rw [load_eq_sum_receipts I π c _ (Nat.succ_le_of_lt u.isLt), hsingle, Finset.sum_singleton]
    apply dust_crosses_after ht (Nat.succ_le_of_lt hut) (hpost.trans_le (le_of_not_gt huAbove)) habove
    intro i hi hui
    have hne : u ≠ i := by
      intro he
      subst i
      omega
    have hsub : {u, i} ⊆ receipts I π c t := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hu
      · exact hi
    have hsum := hbound _ hsub
    rw [Finset.sum_pair hne] at hsum
    linarith only [hsum, huHalf]
  · have huLe : I.size (π u) ≤ 1 / 2 := le_of_not_gt huHalf
    obtain ⟨v, hv, huv, _, hvpre, hvBig, _⟩ := hsecond huLe (hq.trans_lt habove)
    obtain ⟨hvt, hvd⟩ := mem_receipts.mp hv
    have hpair : {u, v} ⊆ receipts I π c t := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hu
      · exact hv
    have hsum := hbound _ hpair
    rw [Finset.sum_pair huv.ne] at hsum
    have hvLe : I.size (π v) ≤ 1 / 2 := by linarith only [hsum, huBig]
    by_cases hAbove : q < I.size (π u) + I.size (π v)
    · exact Or.inr (Or.inr ⟨u, hu, v, hv, huv.ne, huBig, huLe, hvBig, hvLe, hAbove⟩)
    left
    have hpost : load (stateAfter I π (v.val + 1)) c = I.size (π u) + I.size (π v) := by
      rw [preLoad, ← hvd] at hvpre
      rw [load_succ, if_pos hvd, hvpre]
    apply dust_crosses_after ht (Nat.succ_le_of_lt hvt) (hpost.trans_le (le_of_not_gt hAbove)) habove
    intro i hi hvi
    have hneV : i ≠ v := by
      intro he
      subst i
      omega
    have hneU : i ≠ u := by
      intro he
      subst i
      change u.val < v.val at huv
      omega
    have hsub : {i, u, v} ⊆ receipts I π c t := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hi
      · exact hpair ha
    have hsum3 := hbound _ hsub
    have hnot : i ∉ ({u, v} : Finset (Fin I.n)) := by simp [hneU, hneV]
    rw [Finset.sum_insert hnot, Finset.sum_pair huv.ne] at hsum3
    linarith only [hsum3, huBig, hvBig]

end BFAbsolute.Rank78
