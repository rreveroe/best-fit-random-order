import BFAbsolute.Head.DosaSgallStructure
import BFAbsolute.Head.DosaSgallSevenVolume

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

private theorem mono_load_time (I : Instance) (π : Order I) (b t u : ℕ) (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b ≤ load (stateAfter I π u) b := by
  rw [load_eq_sum_receipts I π b t (htu.trans hu), load_eq_sum_receipts I π b u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_receipts.mpr ⟨(mem_receipts.mp hi).1.trans_le htu, (mem_receipts.mp hi).2⟩)
    (fun i _ _ => (I.size_pos (π i)).le)

private theorem after_actual_receipt (I : Instance) (π : Order I) (j : Fin I.n)
    (b : Fin (bins I π)) (hb : finalDest I π j = b) :
    load (stateAfter I π (j.val + 1)) b.val = load (stateAfter I π j.val) b.val + I.size (π j) := by
  have h : b.val = destAt I π j := (congrArg Fin.val hb).symm
  rw [load_succ, if_pos h]

/-- For Appendix E.4: if all pairs of final loads are below 3/2, an
arriving item sent to `C` cannot also fit into a previous bin `B` whose
load already exceeds one half. If it did, (v) gives a later receipt into
`B`; the first such item must strictly reject the now fuller `C`, violating
the pair cap. This follows on the actual trace under first-maximal ties. -/
theorem seven_refuses_when_predecessor_heavy (I : Instance) (π : Order I)
    (hLast : NoFitsAfterLast I π) (B C : Fin (bins I π)) (hBC : B ≠ C)
    (hPair : bfLoad I π B + bfLoad I π C < 3 / 2)
    (j : Fin I.n) (hj : finalDest I π j = C) (hOpen : IsOpenAt I π B j)
    (hh : 1 / 2 < load (stateAfter I π j.val) B.val) :
    1 < load (stateAfter I π j.val) B.val + I.size (π j) := by
  classical
  by_contra! hfit
  have hDestNe : finalDest I π j ≠ B := by rw [hj]; exact hBC.symm
  obtain ⟨a, ha, haDest⟩ := later_receipt_of_fit hLast hOpen hDestNe hfit
  let S := (receipts I π B.val I.n).filter fun i => j < i
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨mem_receipts.mpr ⟨a.isLt, (congrArg Fin.val haDest).symm⟩, ha⟩⟩
  let k := S.min' hS
  obtain ⟨hkR, hjk⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hd : finalDest I π k = B := Fin.ext (mem_receipts.mp hkR).2.symm
  have hBefore : receipts I π B.val k.val = receipts I π B.val j.val := by
    ext i
    rw [mem_receipts, mem_receipts]
    constructor
    · intro ⟨hik, hid⟩
      have hij : i.val < j.val := by
        by_contra! hn
        have hne : i ≠ j := by
          intro he
          apply hDestNe
          apply Fin.ext
          rw [← he]
          exact hid.symm
        have hlt : j < i := lt_of_le_of_ne hn hne.symm
        have hMem : i ∈ S := Finset.mem_filter.mpr ⟨mem_receipts.mpr ⟨i.isLt, hid⟩, hlt⟩
        exact (not_lt_of_ge (Finset.min'_le S _ hMem)) hik
      exact ⟨hij, hid⟩
    · intro ⟨hij, hid⟩
      exact ⟨hij.trans hjk, hid⟩
  have hEq : load (stateAfter I π k.val) B.val = load (stateAfter I π j.val) B.val := by
    rw [load_eq_sum_receipts I π _ _ k.isLt.le, load_eq_sum_receipts I π _ _ j.isLt.le, hBefore]
  have hCmp : load (stateAfter I π j.val) B.val ≤ load (stateAfter I π j.val) C.val := by
    simpa only [hj] using fit_load_le_destination hOpen hfit
  have hPost := after_actual_receipt I π j C hj
  have hAt : load (stateAfter I π (j.val + 1)) C.val ≤ load (stateAfter I π k.val) C.val :=
    mono_load_time I π C.val _ _ (Nat.succ_le_of_lt hjk) k.isLt.le
  have hLt : load (stateAfter I π k.val) B.val < load (stateAfter I π k.val) C.val := by
    linarith only [hEq, hCmp, hPost, hAt, I.size_pos (π j)]
  have hCopen : IsOpenAt I π C k := by
    change C.val < (stateAfter I π k.val).length
    have hc := destAt_lt I π j
    rw [show destAt I π j = C.val from congrArg Fin.val hj] at hc
    exact hc.trans_le (length_mono_between I π (Nat.succ_le_of_lt hjk) k.isLt.le)
  have hReject : 1 < load (stateAfter I π k.val) C.val + I.size (π k) := by
    by_contra! hbad
    have h := fit_load_le_destination hCopen hbad
    rw [hd] at h
    exact (not_le_of_gt hLt) h
  have hbpost := after_actual_receipt I π k B hd
  have hbfinal := mono_load_time I π B.val (k.val + 1) I.n k.isLt le_rfl
  have hcfinal := mono_load_time I π C.val k.val I.n k.isLt.le le_rfl
  unfold bfLoad at hPair
  linarith only [hPair, hReject, hbpost, hbfinal, hcfinal, hEq, hh]

/-- Two receipts of any actual final bin have total size at most one. -/
theorem actual_pair_capacity (I : Instance) (π : Order I) (C : Fin (bins I π))
    (i j : Fin I.n) (hne : i ≠ j) (hi : finalDest I π i = C) (hj : finalDest I π j = C) :
    I.size (π i) + I.size (π j) ≤ 1 := by
  classical
  let S := receipts I π C.val I.n
  have hsub : ({i, j} : Finset (Fin I.n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨mem_receipts.mpr ⟨i.isLt, (congrArg Fin.val hi).symm⟩,
      Finset.singleton_subset_iff.mpr (mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val hj).symm⟩)⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_pair hne, ← load_eq_sum_receipts I π C.val I.n le_rfl] at hs
  rw [load_eq_get _ C] at hs
  exact hs.trans ((prefix_invariant I π I.n).1 _ (List.get_mem _ _)).2

/-- A third receipt refuses `B` if the first two receipts both did, `B`
was open, and the pair of final bins has total load below `3/2`. -/
theorem seven_third_receipt_refuses (I : Instance) (π : Order I)
    (hLast : NoFitsAfterLast I π) (B C : Fin (bins I π)) (hBC : B ≠ C)
    (hPair : bfLoad I π B + bfLoad I π C < 3 / 2)
    (i j z : Fin I.n) (hij : i < j) (hjz : j < z)
    (hi : finalDest I π i = C) (hj : finalDest I π j = C) (hz : finalDest I π z = C)
    (hOpen : IsOpenAt I π B z)
    (hr₁ : 1 < load (stateAfter I π i.val) B.val + I.size (π i))
    (hr₂ : 1 < load (stateAfter I π j.val) B.val + I.size (π j)) :
    1 < load (stateAfter I π z.val) B.val + I.size (π z) := by
  have hp := actual_pair_capacity I π C i j hij.ne hi hj
  apply seven_refuses_when_predecessor_heavy I π hLast B C hBC hPair z hz hOpen
  by_cases hi : I.size (π i) ≤ 1 / 2
  · have h := mono_load_time I π B.val i.val z.val (hij.trans hjz).le z.isLt.le
    linarith only [h, hi, hr₁]
  · have h := mono_load_time I π B.val j.val z.val hjz.le z.isLt.le
    linarith only [h, not_le.mp hi, hp, hr₂]

/-- If three distinct receipts all refuse an earlier bin, the E.4 pair cap
forces that predecessor's final load strictly above three quarters. -/
theorem seven_three_refusals_force_heavy (I : Instance) (π : Order I)
    (B C : Fin (bins I π)) (hPair : bfLoad I π B + bfLoad I π C < 3 / 2)
    (i j z : Fin I.n) (hij : i < j) (hjz : j < z)
    (hi : finalDest I π i = C) (hj : finalDest I π j = C) (hz : finalDest I π z = C)
    (hr₁ : 1 < load (stateAfter I π i.val) B.val + I.size (π i))
    (hr₂ : 1 < load (stateAfter I π j.val) B.val + I.size (π j))
    (hr₃ : 1 < load (stateAfter I π z.val) B.val + I.size (π z)) :
    (3 / 4 : ℝ) < bfLoad I π B := by
  classical
  have him := mono_load_time I π B.val i.val I.n i.isLt.le le_rfl
  have hjm := mono_load_time I π B.val j.val I.n j.isLt.le le_rfl
  have hzm := mono_load_time I π B.val z.val I.n z.isLt.le le_rfl
  let S := receipts I π C.val I.n
  have hs : ({i, j, z} : Finset (Fin I.n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨mem_receipts.mpr ⟨i.isLt, (congrArg Fin.val hi).symm⟩,
      Finset.insert_subset_iff.mpr ⟨mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val hj).symm⟩,
        Finset.singleton_subset_iff.mpr (mem_receipts.mpr ⟨z.isLt, (congrArg Fin.val hz).symm⟩)⟩⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => I.size (π a)) hs
    (fun a _ _ => (I.size_pos (π a)).le)
  rw [Finset.sum_insert (by simp [hij.ne, (hij.trans hjz).ne]), Finset.sum_pair hjz.ne] at hsum
  have hload : (∑ a ∈ S, I.size (π a)) = bfLoad I π C :=
    (load_eq_sum_receipts I π C.val I.n le_rfl).symm
  rw [hload] at hsum
  unfold bfLoad at hPair ⊢
  dsimp only [bfLoad] at hsum
  linarith only [hPair, hsum, him, hjm, hzm, hr₁, hr₂, hr₃]

/-- The last 3+-bin cannot have two predecessors of the preceding type:
its first three receipts force both to exceed three quarters, contradicting
the pair cap. This statement does not yet identify all preceding bins. -/
theorem seven_two_heavy_predecessors_impossible (I : Instance) (π : Order I)
    (B B' : Fin (bins I π))
    (hPair : bfLoad I π B + bfLoad I π B' < 3 / 2)
    (hB : (3 / 4 : ℝ) < bfLoad I π B) (hB' : (3 / 4 : ℝ) < bfLoad I π B') : False := by
  linarith only [hPair, hB, hB']

/-- Once a later regular 2-bin has received its adjacent opening pair,
a third receipt in the preceding 3+-bin contradicts the E.4 pair cap.
The refusal of both members of the opening pair is supplied by regularity. -/
theorem seven_no_interposed_regular_pair (I : Instance) (π : Order I)
    (hLast : NoFitsAfterLast I π) (C D : Fin (bins I π)) (hPair : bfLoad I π C + bfLoad I π D < 3 / 2)
    (a b j : Fin I.n) (hab : b.val = a.val + 1) (hbj : b < j)
    (haDest : finalDest I π a = D) (hbDest : finalDest I π b = D) (hjDest : finalDest I π j = C)
    (hReceipt : receipts I π D.val I.n = {a, b}) (hCD : C ≠ D)
    (ha : 1 < load (stateAfter I π a.val) C.val + I.size (π a))
    (hb : 1 < load (stateAfter I π b.val) C.val + I.size (π b)) : False := by
  have hab' : a < b := by change a.val < b.val; omega
  have hEqual : load (stateAfter I π b.val) C.val = load (stateAfter I π a.val) C.val := by
    have hh : C.val ≠ destAt I π a := by
      change C.val ≠ (finalDest I π a).val
      rw [haDest]
      exact fun he => hCD (Fin.ext he)
    rw [hab, load_succ, if_neg hh, add_zero]
  have hcap := actual_pair_capacity I π D a b hab'.ne haDest hbDest
  have hHalf : 1 / 2 < load (stateAfter I π a.val) C.val := by linarith only [ha, hb, hEqual, hcap]
  have hmon := mono_load_time I π C.val a.val j.val (hab'.trans hbj).le j.isLt.le
  have hh := after_actual_receipt I π j C hjDest
  have hfin := mono_load_time I π C.val (j.val + 1) I.n j.isLt le_rfl
  have hd : ∀ k : Fin I.n, finalDest I π k = D → k ≤ b := by
    intro k hk
    have hmem : k ∈ receipts I π D.val I.n := mem_receipts.mpr ⟨k.isLt, (congrArg Fin.val hk).symm⟩
    rw [hReceipt, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · rw [h]; exact hab'.le
    · rw [h]
  have hf := hLast D b hbDest hd j hbj
  unfold bfLoad at hPair hf
  linarith only [hHalf, hmon, hh, hfin, hf, hPair]

/-- A huge-first bin below `2/3` cannot receive its second item once an
older bin has load at least `2/3` in the OPT-seven pair-cap situation. -/
theorem seven_no_light_huge_first_pair (I : Instance) (π : Order I)
    (D B : Fin (bins I π)) (hPair : bfLoad I π D + bfLoad I π B < 3 / 2)
    (a b : Fin I.n) (hab : a < b)
    (hda : finalDest I π a = D) (hdb : finalDest I π b = D)
    (hhuge : 1 / 2 < I.size (π a)) (hLight : bfLoad I π D < 2 / 3)
    (hO : IsOpenAt I π B b) (hHeavy : 2 / 3 ≤ load (stateAfter I π b.val) B.val) : False := by
  classical
  have hmon := mono_load_time I π D.val b.val I.n b.isLt.le le_rfl
  have hAway : 1 < load (stateAfter I π b.val) B.val + I.size (π b) := by
    by_contra! hb
    have hc := fit_load_le_destination hO hb
    rw [hdb] at hc
    unfold bfLoad at hLight
    linarith only [hLight, hHeavy, hmon, hc]
  have hB := mono_load_time I π B.val b.val I.n b.isLt.le le_rfl
  let S := receipts I π D.val I.n
  have hs : ({a, b} : Finset (Fin I.n)) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨mem_receipts.mpr ⟨a.isLt, (congrArg Fin.val hda).symm⟩,
      Finset.singleton_subset_iff.mpr (mem_receipts.mpr ⟨b.isLt, (congrArg Fin.val hdb).symm⟩)⟩
  have hD := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => I.size (π i)) hs
    (fun i _ _ => (I.size_pos (π i)).le)
  rw [Finset.sum_pair hab.ne] at hD
  have hh : (∑ i ∈ S, I.size (π i)) = bfLoad I π D := (load_eq_sum_receipts I π _ _ le_rfl).symm
  rw [hh] at hD
  unfold bfLoad at hPair
  dsimp only [bfLoad] at hD
  linarith only [hPair, hD, hB, hhuge, hAway]

/-- In seven rows, six occupied rows of two-items and three candidate rows
cannot have all their common rows in the one row allowed to lack a huge
H-item. This arithmetic does not establish the injection of the two-items. -/
theorem seven_find_cross_row (A T bad : Finset (Fin 7)) (hA : 3 ≤ A.card)
    (hT : 6 ≤ T.card) (hbad : bad.card ≤ 1) : ∃ r ∈ A, r ∈ T ∧ r ∉ bad := by
  classical
  by_contra! hn
  have hsub : A ⊆ (Finset.univ \ T) ∪ bad := by
    intro r hr
    by_cases he : r ∈ T
    · exact Finset.mem_union_right _ (hn r hr he)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩)
  have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- The final incompatible cross-pair in E.4, once the pigeonhole hypotheses
and the actual three- and two-bin refusal facts supply the three labels. -/
theorem seven_last_cross_pair_impossible (I : Instance) (π : Order I) {k : ℕ}
    (pack : Label I → Fin k) (hp : ∀ r, rowLoad I pack r ≤ 1)
    (B C : Fin (bins I π)) (hPair : bfLoad I π B + bfLoad I π C < 3 / 2)
    (c₀ c d : Fin I.n) (hc : c₀ ≠ c) (hd₀ : c₀ ≠ d) (hd : c ≠ d)
    (hrow₀ : pack (π c) = pack (π c₀)) (hrow₁ : pack (π d) = pack (π c₀))
    (hHuge : 1 / 2 < I.size (π d))
    (hRef₀ : 1 < bfLoad I π B + I.size (π c₀))
    (hRef : 1 < bfLoad I π C + I.size (π c)) : False := by
  classical
  have hsub : ({π c₀, π c, π d} : Finset (Label I)) ⊆
      Finset.univ.filter (fun a => pack a = pack (π c₀)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hrow₀, hrow₁]
  have hv := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun a _ _ => (I.size_pos a).le)
  rw [Finset.sum_insert (by simp [π.injective.ne hc, π.injective.ne hd₀]), Finset.sum_pair (π.injective.ne hd)] at hv
  have hh := hv.trans (hp (pack (π c₀)))
  linarith only [hh, hHuge, hRef₀, hRef, hPair]

end BFAbsolute.DosaSgall
