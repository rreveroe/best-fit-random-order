import BFAbsolute.Head.DosaSgallCommon

/-! Normalized structure on actual Best Fit prefixes (Dósa–Sgall, Appendix C). -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I}

/-- An actual bin index exists in the prefix just before `j`. -/
def IsOpenAt (I : Instance) (π : Order I) (b : Fin (bins I π)) (j : Fin I.n) : Prop :=
  b.val < (stateAfter I π j.val).length

/-- The exact last-receipt restriction of Lemma 4.1(v), expressed on the arrival clock. -/
def NoFitsAfterLast (I : Instance) (π : Order I) : Prop :=
  ∀ (b : Fin (bins I π)) (k : Fin I.n), finalDest I π k = b →
    (∀ l, finalDest I π l = b → l ≤ k) →
    ∀ j, k < j → 1 < bfLoad I π b + I.size (π j)

private theorem idx_eq {j : Fin I.n} {b : Fin (bins I π)} (h : finalDest I π j = b) :
    b.val = destAt I π j := (congrArg Fin.val h).symm

private theorem idx_ne {b : Fin (bins I π)} {j : Fin I.n} (h : b ≠ finalDest I π j) :
    b.val ≠ destAt I π j := fun e => h (Fin.ext e)

private theorem prefix_mono (b : Fin (bins I π)) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    load (stateAfter I π t) b.val ≤ load (stateAfter I π u) b.val := by
  rw [load_eq_sum_receipts I π b.val t (htu.trans hu), load_eq_sum_receipts I π b.val u hu]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨(mem_receipts.mp hj).1.trans_le htu, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

private theorem prefix_eq_of_no_between (b : Fin (bins I π)) {t u : ℕ} (htu : t ≤ u)
    (hu : u ≤ I.n) (hn : ∀ j : Fin I.n, t ≤ j.val → j.val < u → finalDest I π j ≠ b) :
    load (stateAfter I π t) b.val = load (stateAfter I π u) b.val := by
  rw [load_eq_sum_receipts I π b.val t (htu.trans hu), load_eq_sum_receipts I π b.val u hu]
  congr 1
  ext j
  simp only [mem_receipts]
  constructor
  · exact fun h => ⟨h.1.trans_le htu, h.2⟩
  · intro h
    exact ⟨lt_of_not_ge (fun hge => hn j hge h.1 (Fin.ext h.2.symm)), h.2⟩

private theorem open_of_positive {b : Fin (bins I π)} {j : Fin I.n}
    (h : 0 < load (stateAfter I π j.val) b.val) : IsOpenAt I π b j := by
  change b.val < (stateAfter I π j.val).length
  by_contra! hge
  rw [load_eq_zero_of_ge _ hge] at h
  exact (lt_irrefl _) h

private theorem post_receive {j : Fin I.n} {b : Fin (bins I π)} (h : finalDest I π j = b) :
    load (stateAfter I π (j.val + 1)) b.val = load (stateAfter I π j.val) b.val + I.size (π j) := by
  rw [load_succ, if_pos (idx_eq h)]

/-- A fitting open bin cannot be strictly fuller than the destination. -/
theorem fit_load_le_destination {b : Fin (bins I π)} {j : Fin I.n}
    (hb : IsOpenAt I π b j) (hf : load (stateAfter I π j.val) b.val + I.size (π j) ≤ 1) :
    load (stateAfter I π j.val) b.val ≤ load (stateAfter I π j.val) (finalDest I π j).val := by
  let s := stateAfter I π j.val
  let i : Fin s.length := ⟨b.val, hb⟩
  have hfit : s.get i + I.size (π j) ≤ 1 := by simpa only [← load_eq_get] using hf
  cases ht : target s (I.size (π j)) with
  | none => exact False.elim ((not_lt_of_ge hfit) ((target_eq_none_iff _ _).mp ht i))
  | some k =>
    have hd : (finalDest I π j).val = k.val := by simp [finalDest, destAt, s, ht]
    have hm := ((target_eq_some_iff _ _ _).mp ht).2.1 i hfit
    rw [← load_eq_get s i, ← load_eq_get s k, ← hd] at hm
    exact hm

/-- By (v), fitting an open bin other than the chosen bin certifies a later actual receipt. -/
theorem later_receipt_of_fit (hn : NoFitsAfterLast I π) {b : Fin (bins I π)} {j : Fin I.n}
    (hb : IsOpenAt I π b j) (hne : finalDest I π j ≠ b)
    (hf : load (stateAfter I π j.val) b.val + I.size (π j) ≤ 1) :
    ∃ k, j < k ∧ finalDest I π k = b := by
  classical
  by_contra! hnone
  have hn' (k : Fin I.n) (h : finalDest I π k = b) : k < j :=
    lt_of_le_of_ne (le_of_not_gt (fun hjk => hnone k hjk h)) (fun he => hne (he ▸ h))
  let S := receipts I π b.val I.n
  have hS : S.Nonempty := by
    by_contra h
    have hp := load_pos_of_lt I π j.val b.val hb
    have hm := prefix_mono (I := I) b j.isLt.le le_rfl
    rw [load_eq_sum_receipts I π b.val I.n le_rfl] at hm
    change _ ≤ ∑ l ∈ S, I.size (π l) at hm
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hm
    linarith
  let k := S.max' hS
  have hk : finalDest I π k = b := Fin.ext (mem_receipts.mp (Finset.max'_mem S hS)).2.symm
  have hmax (l) (hl : finalDest I π l = b) : l ≤ k :=
    Finset.le_max' S l (mem_receipts.mpr ⟨l.isLt, idx_eq hl⟩)
  have hr := hn b k hk hmax j (hn' k hk)
  have he := prefix_eq_of_no_between (I := I) b j.isLt.le le_rfl
    (fun l hl _ he => (not_le_of_gt (hn' l he)) hl)
  exact (not_lt_of_ge hf) (by simpa only [bfLoad, ← he] using hr)

private theorem exists_first_later (hn : NoFitsAfterLast I π) {b : Fin (bins I π)} {j : Fin I.n}
    (hb : IsOpenAt I π b j) (hne : finalDest I π j ≠ b)
    (hf : load (stateAfter I π j.val) b.val + I.size (π j) ≤ 1) :
    ∃ k, j < k ∧ finalDest I π k = b ∧
      load (stateAfter I π k.val) b.val = load (stateAfter I π j.val) b.val := by
  classical
  let S := (receipts I π b.val I.n).filter fun k => j < k
  obtain ⟨l, hjl, hl⟩ := later_receipt_of_fit hn hb hne hf
  have hS : S.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨mem_receipts.mpr ⟨l.isLt, idx_eq hl⟩, hjl⟩⟩
  let k := S.min' hS
  have hk := Finset.mem_filter.mp (Finset.min'_mem S hS)
  refine ⟨k, hk.2, Fin.ext (mem_receipts.mp hk.1).2.symm, ?_⟩
  symm
  apply prefix_eq_of_no_between b hk.2.le k.isLt.le
  intro i hji hik hi
  have hji' : j < i := lt_of_le_of_ne hji (fun he => hne (he ▸ hi))
  exact (not_le_of_gt hik) (Finset.min'_le S i
    (Finset.mem_filter.mpr ⟨mem_receipts.mpr ⟨i.isLt, idx_eq hi⟩, hji'⟩))

/-- A small arrival destined for a common-sized bin has maximum common preload (4.2(ii)). -/
theorem small_receipt_max_common {a : Fin (bins I π)} {j : Fin I.n}
    (ha : IsOpenAt I π a j) (hs : bfLoad I π a < 5 / 6) (hj : I.size (π j) ≤ 1 / 6) :
    load (stateAfter I π j.val) a.val ≤ load (stateAfter I π j.val) (finalDest I π j).val := by
  apply fit_load_le_destination ha
  have hm := prefix_mono (I := I) a j.isLt.le le_rfl
  change _ ≤ bfLoad I π a at hm
  linarith

/-- Lemma 4.2(iv): a small receipt in a later common bin forces a strictly
later non-small receipt in any earlier open common bin. In particular the
paper's `C1`, `C2` satisfy the hypotheses. -/
theorem later_nonsmall_of_small_common (hn : NoFitsAfterLast I π)
    {a b : Fin (bins I π)} {j : Fin I.n} (ha : IsOpenAt I π a j) (hab : a ≠ b)
    (hja : finalDest I π j = b) (hsa : bfLoad I π a < 5 / 6) (hsb : bfLoad I π b < 5 / 6)
    (hj : I.size (π j) ≤ 1 / 6) : ∃ k, j < k ∧ finalDest I π k = a ∧ 1 / 6 < I.size (π k) := by
  have hm := prefix_mono (I := I) a j.isLt.le le_rfl
  change _ ≤ bfLoad I π a at hm
  obtain ⟨k, hjk, hk, he⟩ := exists_first_later hn ha (hja ▸ hab.symm) (by linarith)
  refine ⟨k, hjk, hk, ?_⟩
  by_contra! hs
  have hmax := small_receipt_max_common ha hsa hj
  rw [hja] at hmax
  have hpost := post_receive hja
  have hmono := prefix_mono (I := I) b (Nat.succ_le_of_lt hjk) k.isLt.le
  have hold : IsOpenAt I π b k := open_of_positive (by
    linarith [hmax, load_pos_of_lt I π j.val a.val ha, I.size_pos (π j)])
  have hm' := small_receipt_max_common hold hsb hs
  rw [hk, he] at hm'
  linarith [I.size_pos (π j)]

/-- Lemma 4.3(i): the competitor `G` that fits `f₂` supplies a later actual
receipt refused by `F`, even at its final load. The disjoint offline row is
used here only through the capacity of the pair `d₀ + f₁`. The opening
clock and adjacency are the actual trace properties from (iii). -/
theorem freaky_witness (hn : NoFitsAfterLast I π)
    {F G : Fin (bins I π)} {d₀ f₁ f₂ : Fin I.n} (hFG : F ≠ G)
    (h₁ : finalDest I π f₁ = F) (h₂ : finalDest I π f₂ = F)
    (hop : F.val = (stateAfter I π f₁.val).length) (hadj : f₁.val + 1 = f₂.val)
    (hG : IsOpenAt I π G f₁) (hpair : I.size (π d₀) + I.size (π f₁) ≤ 1)
    (hfit : load (stateAfter I π f₂.val) G.val + I.size (π f₂) ≤ 1) :
    ∃ g₀, f₂ < g₀ ∧ finalDest I π g₀ = G ∧
      RefusesAt I π F g₀ ∧ 1 < bfLoad I π F + I.size (π g₀) ∧
      1 + I.size (π d₀) < bfLoad I π F + bfLoad I π G := by
  have hGopen : IsOpenAt I π G f₂ := hG.trans_le
    (length_mono_between I π (by omega : f₁.val ≤ f₂.val) f₂.isLt.le)
  obtain ⟨g₀, hgt, hg₀, he⟩ := exists_first_later hn hGopen (h₂ ▸ hFG) hfit
  have hmax := fit_load_le_destination hGopen hfit
  rw [h₂] at hmax
  have hpost := post_receive h₂
  have hmono := prefix_mono (I := I) F (Nat.succ_le_of_lt hgt) g₀.isLt.le
  have hstrict : load (stateAfter I π g₀.val) G.val < load (stateAfter I π g₀.val) F.val := by
    linarith [I.size_pos (π f₂)]
  have hold : IsOpenAt I π F g₀ := open_of_positive (by
    have hp := load_pos_of_lt I π f₂.val G.val hGopen
    linarith)
  have hRg : RefusesAt I π F g₀ := by
    apply lt_of_not_ge
    intro hf
    have hm := fit_load_le_destination hold hf
    rw [hg₀] at hm
    exact (not_le_of_gt hstrict) hm
  have hRf : 1 < bfLoad I π F + I.size (π g₀) :=
    hRg.trans_le (add_le_add_right (prefix_mono (I := I) F g₀.isLt.le le_rfl) _)
  have hR₁ : RefusesAt I π G f₁ := by
    let s := stateAfter I π f₁.val
    have hnone : target s (I.size (π f₁)) = none := by
      cases ht : target s (I.size (π f₁)) with
      | none => rfl
      | some k =>
        have hd : destAt I π f₁ = k.val := by simp [destAt, s, ht]
        have hk := k.isLt
        change k.val < (stateAfter I π f₁.val).length at hk
        have h := idx_eq h₁
        omega
    simpa only [RefusesAt, ← load_eq_get] using
      (target_eq_none_iff _ _).mp hnone ⟨G.val, hG⟩
  have hmono₁ := prefix_mono (I := I) G (by omega : f₁.val ≤ f₂.val) f₂.isLt.le
  have hpostG := post_receive hg₀
  have hcapG := prefix_mono (I := I) G (Nat.succ_le_of_lt g₀.isLt) le_rfl
  change _ ≤ bfLoad I π G at hcapG
  refine ⟨g₀, hgt, hg₀, hRg, hRf, ?_⟩
  unfold RefusesAt at hR₁
  linarith

/-- Actual adjacent opening pair, the timing part of Lemma 4.1(iii). -/
structure AdjacentOpeningPair (I : Instance) (π : Order I) (b : Fin (bins I π))
    (c d : Fin I.n) : Prop where
  first_dest : finalDest I π c = b
  second_dest : finalDest I π d = b
  opens : b.val = (stateAfter I π c.val).length
  adjacent : c.val + 1 = d.val

private theorem refuses_at_open {b a : Fin (bins I π)} {j : Fin I.n}
    (h : finalDest I π j = b) (hop : b.val = (stateAfter I π j.val).length)
    (ha : IsOpenAt I π a j) : RefusesAt I π a j := by
  let s := stateAfter I π j.val
  have ht : target s (I.size (π j)) = none := by
    cases ht : target s (I.size (π j)) with
    | none => rfl
    | some k =>
      have hd : destAt I π j = k.val := by simp [destAt, s, ht]
      have hk : k.val < (stateAfter I π j.val).length := k.isLt
      have he := idx_eq h
      omega
  simpa only [RefusesAt, ← load_eq_get] using (target_eq_none_iff _ _).mp ht ⟨a.val, ha⟩

private theorem opening_pair_preload {b : Fin (bins I π)} {c d : Fin I.n}
    (h : AdjacentOpeningPair I π b c d) :
    load (stateAfter I π d.val) b.val = I.size (π c) := by
  rw [← h.adjacent, post_receive h.first_dest, load_eq_zero_of_ge _ h.opens.ge, zero_add]

/-- A non-huge opener makes both actual adjacent opening receipts fail in all
bins already open before it; the two-item refusal is not a normalization axiom. -/
theorem opening_pair_refuses_of_nonhuge {b a : Fin (bins I π)} {c d : Fin I.n}
    (h : AdjacentOpeningPair I π b c d) (ha : IsOpenAt I π a c)
    (hsmall : I.size (π c) ≤ 1 / 2) : RefusesAt I π a c ∧ RefusesAt I π a d := by
  have ho : IsOpenAt I π a d := ha.trans_le
    (length_mono_between I π (by have := h.adjacent; omega : c.val ≤ d.val) d.isLt.le)
  have hp : preLoad I π d ≤ 1 / 2 := by
    simpa only [preLoad, ← idx_eq h.second_dest, opening_pair_preload h] using hsmall
  have hne : a.val ≠ destAt I π d := by
    rw [← idx_eq h.second_dest, h.opens]
    exact ha.ne
  exact ⟨refuses_at_open h.first_dest h.opens ha, by
    simpa only [RefusesAt, ← load_eq_get] using
      low_destination_rejected_elsewhere I π d hp ⟨a.val, ho⟩ hne⟩

/-- Lemma 4.2(i) for a regular common bin. On the exceptional huge-opener
branch, the paper's definition of regularity supplies the second refusal;
otherwise it follows from the actual adjacent pair and BF maximality. -/
theorem regular_nonsmall_refused {a b : Fin (bins I π)} {c d j : Fin I.n}
    (h : AdjacentOpeningPair I π b c d) (ha : IsOpenAt I π a c)
    (hregular : I.size (π c) ≤ 1 / 2 ∨ RefusesAt I π a d)
    (hb : finalDest I π j = b) (hs : bfLoad I π b < 5 / 6)
    (hj : 1 / 6 < I.size (π j)) : RefusesAt I π a j := by
  have hc := refuses_at_open h.first_dest h.opens ha
  have hd := hregular.elim (fun hh => (opening_pair_refuses_of_nonhuge h ha hh).2) id
  by_cases hjc : j = c
  · simpa only [hjc] using hc
  by_cases hjd : j = d
  · simpa only [hjd] using hd
  have ho : c < j := by
    by_contra! hle
    have hlt : j < c := lt_of_le_of_ne hle hjc
    have hm := length_mono_between I π (by exact Nat.succ_le_of_lt hlt : j.val + 1 ≤ c.val) c.isLt.le
    have hdest : destAt I π j < (stateAfter I π (j.val + 1)).length := destAt_lt I π j
    rw [← idx_eq hb] at hdest
    exact (not_le_of_gt (hdest.trans_le hm)) h.opens.ge
  have hadj := h.adjacent
  have hdj : d < j := by
    have hne : j.val ≠ d.val := fun he => hjd (Fin.ext he)
    change d.val < j.val
    omega
  exact later_receipt_refused I π a b c d j (by have hh := h.adjacent; intro hcd; rw [hcd] at hh; omega) ho hdj
    h.first_dest h.second_dest hb hc hd hs hj

private theorem exists_last_receipt {b : Fin (bins I π)} {j : Fin I.n}
    (hb : IsOpenAt I π b j) : ∃ k, finalDest I π k = b ∧ ∀ l, finalDest I π l = b → l ≤ k := by
  classical
  let S := receipts I π b.val I.n
  have hS : S.Nonempty := by
    by_contra h
    have hp := load_pos_of_lt I π j.val b.val hb
    have hm := prefix_mono (I := I) b j.isLt.le le_rfl
    rw [load_eq_sum_receipts I π b.val I.n le_rfl] at hm
    change _ ≤ ∑ l ∈ S, I.size (π l) at hm
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hm
    linarith
  refine ⟨S.max' hS, Fin.ext (mem_receipts.mp (Finset.max'_mem S hS)).2.symm, ?_⟩
  exact fun l hl => Finset.le_max' S l (mem_receipts.mpr ⟨l.isLt, idx_eq hl⟩)

/-- Lemma 4.2(iii), first assertion, for any destination of the arrival.
Of the two last receipts, the later one arrives after the current small
arrival and must itself be small, so it fits the already completed bin. -/
theorem no_small_with_two_high_common (hn : NoFitsAfterLast I π)
    {a b : Fin (bins I π)} {j : Fin I.n} (hab : a ≠ b)
    (hsa : bfLoad I π a < 5 / 6) (hsb : bfLoad I π b < 5 / 6)
    (ha : 2 / 3 ≤ load (stateAfter I π j.val) a.val)
    (hb : 2 / 3 ≤ load (stateAfter I π j.val) b.val) : 1 / 6 < I.size (π j) := by
  by_contra! hj
  have hoa := open_of_positive (by linarith : 0 < load (stateAfter I π j.val) a.val)
  have hob := open_of_positive (by linarith : 0 < load (stateAfter I π j.val) b.val)
  obtain ⟨k, hk, hka⟩ := exists_last_receipt hoa
  obtain ⟨l, hl, hlb⟩ := exists_last_receipt hob
  have hforward {v : Fin (bins I π)} (hv : IsOpenAt I π v j) (hsv : bfLoad I π v < 5 / 6)
      (hne : finalDest I π j ≠ v) {u : Fin I.n} (hmax : ∀ i, finalDest I π i = v → i ≤ u) : j < u := by
    have hm : load (stateAfter I π j.val) v.val ≤ bfLoad I π v := prefix_mono (I := I) v j.isLt.le le_rfl
    obtain ⟨i, hji, hi⟩ := later_receipt_of_fit hn hv hne (by linarith)
    exact hji.trans_le (hmax i hi)
  have hlate : j < k ∨ j < l := by
    by_cases he : finalDest I π j = a
    · exact Or.inr (hforward hob hsb (he ▸ hab) hlb)
    · exact Or.inl (hforward hoa hsa he hka)
  have hkne : k ≠ l := fun he => hab (hk.symm.trans (he ▸ hl))
  have hsmall {v : Fin (bins I π)} {u : Fin I.n} (hvu : finalDest I π u = v)
      (hsv : bfLoad I π v < 5 / 6) (hh : 2 / 3 ≤ load (stateAfter I π j.val) v.val)
      (ht : j < u) : I.size (π u) ≤ 1 / 6 := by
    have hp := post_receive hvu
    have hm := prefix_mono (I := I) v ht.le u.isLt.le
    have hu : load (stateAfter I π (u.val + 1)) v.val ≤ bfLoad I π v :=
      prefix_mono (I := I) v (Nat.succ_le_of_lt u.isLt) le_rfl
    linarith
  rcases lt_or_gt_of_ne hkne with hkl | hlk
  · have hjl := hlate.elim (fun h => h.trans hkl) id
    linarith [hn a k hk hka l hkl, hsmall hl hsb hb hjl]
  · have hjk := hlate.elim id (fun h => h.trans hlk)
    linarith [hn b l hl hlb k hlk, hsmall hk hsa ha hjk]

/-- Lemma 4.3(ii), for any two regular common predecessors `A`, `B`,
with `B` opened later. `B` has a nonhuge opener because this is the freaky
case, where `F` is the only exceptional common bin. -/
theorem freaky_two_predecessors (hn : NoFitsAfterLast I π)
    {A B F : Fin (bins I π)} {c d f₁ f₂ : Fin I.n}
    (hB : AdjacentOpeningPair I π B c d) (hF : AdjacentOpeningPair I π F f₁ f₂)
    (hAold : IsOpenAt I π A c) (hBtime : d < f₁)
    (hsA : bfLoad I π A < 5 / 6) (hsB : bfLoad I π B < 5 / 6) (hsF : bfLoad I π F < 5 / 6)
    (hc : I.size (π c) ≤ 1 / 2) (hf₁ : 1 / 2 < I.size (π f₁)) :
    2 / 3 < bfLoad I π F ∧ 2 < bfLoad I π A + bfLoad I π B + bfLoad I π F := by
  let L (b : Fin (bins I π)) := load (stateAfter I π f₂.val) b.val
  have htime : f₁ < f₂ := by have := hF.adjacent; change f₁.val < f₂.val; omega
  have hcd : c < d := by have := hB.adjacent; change c.val < d.val; omega
  have hA₁ : IsOpenAt I π A f₁ := hAold.trans_le
    (length_mono_between I π (hcd.trans hBtime).le f₁.isLt.le)
  have hB₁ : IsOpenAt I π B f₁ := by
    have he := destAt_lt I π d
    rw [← idx_eq hB.second_dest] at he
    exact he.trans_le (length_mono_between I π (Nat.succ_le_of_lt hBtime) f₁.isLt.le)
  have hAF : A ≠ F := fun he => (Nat.ne_of_lt hA₁) ((congrArg Fin.val he).trans hF.opens)
  have hBF : B ≠ F := fun he => (Nat.ne_of_lt hB₁) ((congrArg Fin.val he).trans hF.opens)
  have href := opening_pair_refuses_of_nonhuge hB hAold hc
  have hAc := prefix_mono (I := I) A (hcd.trans (hBtime.trans htime)).le f₂.isLt.le
  have hAd := prefix_mono (I := I) A (hBtime.trans htime).le f₂.isLt.le
  have hBd := prefix_mono (I := I) B (Nat.succ_le_of_lt (hBtime.trans htime)) f₂.isLt.le
  rw [post_receive hB.second_dest, opening_pair_preload hB] at hBd
  have hhigh : 2 / 3 ≤ L A ∨ 2 / 3 ≤ L B := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := h
    change _ ≤ L A at hAc hAd
    change _ ≤ L B at hBd
    unfold RefusesAt at href
    linarith [href.1, href.2]
  have hf₂ : 1 / 6 < I.size (π f₂) := by
    by_contra! hn₂
    have aux (a : Fin (bins I π)) (ha : a ≠ F) (hs : bfLoad I π a < 5 / 6)
        (hh : 2 / 3 ≤ L a) : False := by
      have hm := small_receipt_max_common (open_of_positive (by change 0 < L a; linarith)) hs hn₂
      rw [hF.second_dest] at hm
      have hFhigh : 2 / 3 ≤ L F := hh.trans hm
      exact (not_lt_of_ge hn₂) (no_small_with_two_high_common hn ha hs hsF hh hFhigh)
    exact hhigh.elim (aux A hAF hsA) (aux B hBF hsB)
  have hFl := prefix_mono (I := I) F (Nat.succ_le_of_lt f₂.isLt) le_rfl
  rw [post_receive hF.second_dest] at hFl
  change L F + _ ≤ bfLoad I π F at hFl
  have hLp : L F = I.size (π f₁) := opening_pair_preload hF
  have hlow : L F < 2 / 3 := by linarith
  have hsecond (b : Fin (bins I π)) (hh : 2 / 3 ≤ L b) : 1 < bfLoad I π b + I.size (π f₂) := by
    have hr : RefusesAt I π b f₂ := by
      apply lt_of_not_ge
      intro hfit
      have hm := fit_load_le_destination (open_of_positive (by change 0 < L b; linarith)) hfit
      rw [hF.second_dest] at hm
      change L b ≤ L F at hm
      linarith
    exact hr.trans_le (add_le_add_right (prefix_mono (I := I) b f₂.isLt.le le_rfl) _)
  have hfirst (b : Fin (bins I π)) (ho : IsOpenAt I π b f₁) :
      1 < bfLoad I π b + I.size (π f₁) :=
    (refuses_at_open hF.first_dest hF.opens ho).trans_le
      (add_le_add_right (prefix_mono (I := I) b f₁.isLt.le le_rfl) _)
  refine ⟨by linarith, ?_⟩
  rcases hhigh with ha | hb
  · linarith [hsecond A ha, hfirst B hB₁]
  · linarith [hfirst A hA₁, hsecond B hb]

end BFAbsolute.DosaSgall
