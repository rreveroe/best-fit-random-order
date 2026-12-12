import BFAbsolute.Tail.GuardCompletion

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut

/-- A reserved arrival (when present) enters an old bin from at most half load. -/
def ReserveAdmissible (I : Instance) (π : Order I) (r : Option (Fin I.n)) : Prop :=
  ∀ j, r = some j → dustCut I π ≤ j.val ∧ destAt I π j < oldAtCut I π ∧ preLoad I π j ≤ 1 / 2

/-- Usable payment on an actual core arrival. A reserved large arrival still
has another half unit available; a reserved medium does not. -/
def Pays (I : Instance) (π : Order I) (r : Option (Fin I.n)) (j : Fin I.n) : Prop :=
  (dustCut I π ≤ j.val ∧ 1 / 4 < itemSize I π j ∧ destAt I π j < oldAtCut I π ∧
    (r ≠ some j ∨ 1 / 2 < itemSize I π j)) ∨ Completion I π j

private theorem nonpay_old_must_be_reserved {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    (j : Fin I.n) (hj : dustCut I π ≤ j.val) (hc : 1 / 4 < itemSize I π j)
    (hold : destAt I π j < oldAtCut I π) (hn : ¬ Pays I π r j) : r = some j := by
  by_contra he
  exact hn (Or.inl ⟨hj, hc, hold, Or.inl he⟩)

theorem nonpay_preLoad_le_half {I : Instance} {π : Order I} {r : Option (Fin I.n)} (hr : ReserveAdmissible I π r)
    (j : Fin I.n) (hj : dustCut I π ≤ j.val) (hc : 1 / 4 < itemSize I π j) (hn : ¬ Pays I π r j) :
    preLoad I π j ≤ 1 / 2 := by
  by_cases hold : destAt I π j < oldAtCut I π
  · exact (hr j (nonpay_old_must_be_reserved j hj hc hold hn)).2.2
  · exact le_of_not_gt (fun hp => hn (Or.inr (completes_above_half j hj hc (Nat.le_of_not_gt hold) hp)))

theorem nonpay_large_opens {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    (j : Fin I.n) (hj : dustCut I π ≤ j.val) (hL : 1 / 2 < itemSize I π j) (hn : ¬ Pays I π r j) :
    preLoad I π j = 0 := by
  by_cases hold : destAt I π j < oldAtCut I π
  · exact (hn (Or.inl ⟨hj, by linarith only [hL], hold, Or.inr hL⟩)).elim
  · exact le_antisymm
      (le_of_not_gt fun hp => hn (Or.inr (completes_large_with_recipient j hj hL (Nat.le_of_not_gt hold) hp)))
      (atLoad_nonneg _ _ _ _)

private theorem nonpay_rejects_guard {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    {o g : ℕ} (hG : GuardHere I π o g) (hcut : dustCut I π ≤ o) (hr : ReserveAdmissible I π r)
    (j : Fin I.n) (hot : o ≤ j.val) (hc : 1 / 4 < itemSize I π j) (hn : ¬ Pays I π r j) :
    1 - itemSize I π j < atLoad I π g j.val := by
  have hg := hG.above hot j.isLt.le
  have hp := nonpay_preLoad_le_half hr j (hcut.trans hot) hc hn
  by_contra! hf
  have hs := offer_load_le_preLoad j (by linarith only [hg]) (by linarith only [hf])
  linarith only [hs, hp, hg]

/-- If a first medium is uncharged, the designated excluded arrival cannot
come strictly later. Before it the reserved old bin is already present and
at most half full, so it would accept the first medium. -/
theorem reserve_not_later_than_first {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    (hr : ReserveAdmissible I π r) (x y : Fin I.n) (hxy : x < y)
    (hx : dustCut I π ≤ x.val) (hm : Medium (itemSize I π x)) (hquiet : ¬ Pays I π r x) :
    r ≠ some y := by
  intro hs
  obtain ⟨_, hyold, hyhalf⟩ := hr y hs
  let b := destAt I π y
  have hb : b < (stateAfter I π x.val).length := hyold.trans_le (length_mono_between I π hx x.isLt.le)
  have hp := load_pos_of_lt I π x.val b hb
  have hv : atLoad I π b x.val ≤ 1 / 2 := (atLoad_mono I π hxy.le y.isLt.le).trans hyhalf
  have hxpre := nonpay_preLoad_le_half hr x hx hm.1 hquiet
  have hfit := offer_load_le_preLoad x hp (by linarith only [hv, hm.2])
  have he : b = destAt I π x := same_low_bin x.isLt.le hp (hp.trans_le hfit) hv hxpre
  have h_old : destAt I π x < oldAtCut I π := he ▸ hyold
  have he' := nonpay_old_must_be_reserved x hx hm.1 h_old hquiet
  exact hxy.ne (Option.some.inj (he'.symm.trans hs))

/-- Consecutive nonpaying medium moves: if the earlier item opens, the later
one consumes its bare bin. It cannot use a different low bin. -/
theorem medium_pair_after_open {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    (hr : ReserveAdmissible I π r) (x y : Fin I.n) (hxy : x < y) (hx : dustCut I π ≤ x.val)
    (hmx : Medium (itemSize I π x)) (hmy : Medium (itemSize I π y)) (hzero : preLoad I π x = 0)
    (hgap : ∀ j : Fin I.n, x < j → j < y → itemSize I π j ≤ 1 / 4)
    (hyquiet : ¬ Pays I π r y) :
    atLoad I π (destAt I π y) (y.val + 1) = itemSize I π x + itemSize I π y := by
  have he := medium_waits_through_dust x y hxy hx hmx hzero hgap
  have ha : 0 < atLoad I π (destAt I π x) y.val := by rw [he]; exact I.size_pos _
  have hb := offer_load_le_preLoad y ha (by linarith only [he, hmx.2, hmy.2])
  have hyhalf := nonpay_preLoad_le_half hr y (hx.trans hxy.le) hmy.1 hyquiet
  have he' : destAt I π x = destAt I π y :=
    same_low_bin y.isLt.le ha (ha.trans_le hb) (he ▸ hmx.2) hyhalf
  rw [destination_after]
  have hy : preLoad I π y = itemSize I π x := by
    change atLoad I π (destAt I π y) y.val = _
    rwa [← he']
  rw [hy]

/-- If the earlier unpaid medium consumes a low bin, the next unpaid medium
opens a bin. The two cases of the first receipt are a new bin or the sole
reserved old receipt; in either case no eligible new low bin remains. -/
theorem next_medium_opens_after_consumption {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    (hr : ReserveAdmissible I π r) (x y : Fin I.n) (hxy : x < y) (hx : dustCut I π ≤ x.val)
    (hmx : Medium (itemSize I π x)) (hmy : Medium (itemSize I π y)) (hpx : 0 < preLoad I π x)
    (hgap : ∀ j : Fin I.n, x < j → j < y → itemSize I π j ≤ 1 / 4)
    (hxquiet : ¬ Pays I π r x) (hyquiet : ¬ Pays I π r y) : preLoad I π y = 0 := by
  have hy := hx.trans hxy.le
  have hxn := nonpay_preLoad_le_half hr x hx hmx.1 hxquiet
  have hyn := nonpay_preLoad_le_half hr y hy hmy.1 hyquiet
  have hyr := reserve_not_later_than_first hr x y hxy hx hmx hxquiet
  have hynew : oldAtCut I π ≤ destAt I π y := Nat.le_of_not_gt
    (fun hold => hyr (nonpay_old_must_be_reserved y hy hmy.1 hold hyquiet))
  let b := destAt I π y
  by_cases he : b = destAt I π x
  · have hnew : oldAtCut I π ≤ destAt I π x := he ▸ hynew
    have hp : 1 / 4 < preLoad I π x := new_positive_load_gt_quarter x.isLt.le hnew hpx
    have ha := atLoad_mono I π (b := b) (Nat.succ_le_of_lt hxy) y.isLt.le
    rw [he, destination_after] at ha
    have hh : preLoad I π x + itemSize I π x ≤ preLoad I π y := by
      change preLoad I π x + itemSize I π x ≤ atLoad I π b y.val
      rw [he]
      exact ha
    linarith only [hh, hp, hmx.1, hyn]
  · have hb₀ : atLoad I π b x.val = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (atLoad_nonneg _ _ _ _)
      intro hh
      have ha := atLoad_mono I π (b := b) hxy.le y.isLt.le
      have hhalf : atLoad I π b x.val ≤ 1 / 2 := ha.trans hyn
      exact he (same_low_bin x.isLt.le hh hpx hhalf hxn)
    have hb₁ : atLoad I π b (x.val + 1) = 0 := by rw [atLoad_succ, if_neg he, add_zero, hb₀]
    have h := low_stays_until_core (I := I) (π := π) b (hx.trans (Nat.le_succ _))
      (Nat.succ_le_of_lt hxy) y.isLt.le (by rw [hb₁]; norm_num)
      (fun i hi hi' _ => hgap i (show x.val < i.val by omega) hi')
    exact h.trans hb₁

/-- Both types of payable seed are checked in the physical clock, with the
reservation left untouched. Strict inequalities compare loads only. -/
theorem guard_lt_interval {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    {o g : ℕ} (hG : GuardHere I π o g) (hcut : dustCut I π ≤ o) (hr : ReserveAdmissible I π r)
    (x w : Fin I.n) (hxw : x < w) (ho : o ≤ x.val) (u : ℝ)
    (hx : 1 / 2 < itemSize I π x) (hxu : itemSize I π x ≤ u)
    (hw : Medium (itemSize I π w)) (hwu : itemSize I π w ≤ 1 - u) :
    (atLoad I π g x.val ≤ u ∧ u < atLoad I π g w.val) ∨
      ∃ j : Fin I.n, x ≤ j ∧ j ≤ w ∧ Pays I π r j := by
  classical
  by_cases hex : ∃ j : Fin I.n, x ≤ j ∧ j ≤ w ∧ Pays I π r j
  · exact Or.inr hex
  left
  have hn (j : Fin I.n) (h₁ : x ≤ j) (h₂ : j ≤ w) : ¬ Pays I π r j := fun h => hex ⟨j, h₁, h₂, h⟩
  have hox : o ≤ w.val := ho.trans hxw.le
  have hwrej := nonpay_rejects_guard hG hcut hr w hox hw.1 (hn w hxw.le le_rfl)
  refine ⟨?_, by linarith only [hwrej, hwu]⟩
  by_contra! hguard
  have hzero := nonpay_large_opens x (hcut.trans ho) hx (hn x le_rfl hxw.le)
  have hbin : atLoad I π (destAt I π x) (x.val + 1) = itemSize I π x := by rw [destination_after, hzero, zero_add]
  have hprotected : atLoad I π (destAt I π x) w.val = itemSize I π x := by
    rw [← hbin]
    apply clean_under_guard hG (ho.trans (Nat.le_succ _)) (Nat.succ_le_of_lt hxw) w.isLt.le
    · rwa [hbin]
    · rw [hbin]
      exact (hxu.trans_lt hguard).trans_le (atLoad_mono I π (Nat.le_succ _) x.isLt)
    · intro j hj hj' hc
      have hxj : x ≤ j := Nat.le_of_lt (Nat.lt_of_succ_le hj)
      exact nonpay_preLoad_le_half hr j ((hcut.trans ho).trans hxj) hc (hn j hxj hj'.le)
  have hp : 0 < atLoad I π (destAt I π x) w.val := by rw [hprotected]; exact I.size_pos _
  have hf := offer_load_le_preLoad w hp (by linarith only [hprotected, hxu, hwu])
  have hpre := nonpay_preLoad_le_half hr w (hcut.trans hox) hw.1 (hn w hxw.le le_rfl)
  linarith only [hf, hpre, hprotected, hx]

/-- The four seed types use this common size test: either of the two possible
pairs fits the terminal item and is strictly lighter than the guard which
rejected the first seed item. Dust can intervene between core slots. -/
theorem guard_seed_interval {I : Instance} {π : Order I} {r : Option (Fin I.n)}
    {o g : ℕ} (hG : GuardHere I π o g) (hcut : dustCut I π ≤ o) (hr : ReserveAdmissible I π r)
    (x y z w : Fin I.n) (hxy : x < y) (hyz : y < z) (hzw : z < w) (ho : o ≤ x.val)
    (hx : Medium (itemSize I π x)) (hy : Medium (itemSize I π y))
    (hz : Medium (itemSize I π z)) (hw : Medium (itemSize I π w))
    (hgap₁ : ∀ j : Fin I.n, x < j → j < y → itemSize I π j ≤ 1 / 4)
    (hgap₂ : ∀ j : Fin I.n, y < j → j < z → itemSize I π j ≤ 1 / 4)
    (hxyg : itemSize I π x + itemSize I π y + itemSize I π x ≤ 1)
    (hyzg : itemSize I π y + itemSize I π z + itemSize I π x ≤ 1)
    (hxyw : itemSize I π x + itemSize I π y + itemSize I π w ≤ 1)
    (hyzw : itemSize I π y + itemSize I π z + itemSize I π w ≤ 1) :
    ∃ j : Fin I.n, x ≤ j ∧ j ≤ w ∧ Pays I π r j := by
  classical
  by_contra hnone
  have hn (j : Fin I.n) (h₁ : x ≤ j) (h₂ : j ≤ w) : ¬ Pays I π r j := fun h => hnone ⟨j, h₁, h₂, h⟩
  have hcₓ := hcut.trans ho
  have hc_y := hcₓ.trans hxy.le
  have hxw := hxy.trans (hyz.trans hzw)
  have hyw := hyz.trans hzw
  have hguard := nonpay_rejects_guard hG hcut hr x ho hx.1 (hn x le_rfl hxw.le)
  have hm (a b : Fin I.n) (hxa : x ≤ a) (hab : a < b) (hbw : b < w)
      (ha : Medium (itemSize I π a)) (hb : Medium (itemSize I π b))
      (h0 : preLoad I π a = 0) (hgap : ∀ j : Fin I.n, a < j → j < b → itemSize I π j ≤ 1 / 4)
      (hgc : itemSize I π a + itemSize I π b + itemSize I π x ≤ 1)
      (hfit : itemSize I π a + itemSize I π b + itemSize I π w ≤ 1) : False := by
    have hxb := hxa.trans hab.le
    have he := medium_pair_after_open hr a b hab (hcₓ.trans hxa) ha hb h0 hgap (hn b hxb hbw.le)
    have hcross : x.val ≤ b.val + 1 := (show x.val ≤ b.val from hxb).trans (Nat.le_succ _)
    have horder := atLoad_mono I π (b := g) hcross b.isLt
    have hclean : atLoad I π (destAt I π b) w.val = itemSize I π a + itemSize I π b := by
      rw [← he]
      apply clean_under_guard hG (ho.trans hcross) (Nat.succ_le_of_lt hbw) w.isLt.le
      · rw [he]; linarith only [ha.1, hb.1]
      · rw [he]; linarith only [hgc, hguard, horder]
      · intro i hi hi' hc
        have hxi : x.val ≤ i.val := hcross.trans hi
        exact nonpay_preLoad_le_half hr i (hcₓ.trans hxi) hc (hn i hxi hi'.le)
    have hpre := nonpay_preLoad_le_half hr w (hcₓ.trans hxw.le) hw.1 (hn w hxw.le le_rfl)
    have hp : 0 < atLoad I π (destAt I π b) w.val := by rw [hclean]; linarith only [ha.1, hb.1]
    have hforce := offer_load_le_preLoad w hp (by rwa [hclean])
    linarith only [hforce, hpre, hclean, ha.1, hb.1]
  by_cases h0 : preLoad I π x = 0
  · exact hm x y le_rfl hxy hyw hx hy h0 hgap₁ hxyg hxyw
  · have hpos : 0 < preLoad I π x := lt_of_le_of_ne (atLoad_nonneg _ _ _ _) (Ne.symm h0)
    have hyzero := next_medium_opens_after_consumption hr x y hxy hcₓ hx hy hpos hgap₁
      (hn x le_rfl hxw.le) (hn y hxy.le hyw.le)
    exact hm y z hxy.le hyz hzw hy hz hyzero hgap₂ hyzg hyzw

end BFAbsolute.Tail
