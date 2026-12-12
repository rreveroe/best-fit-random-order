import BFAbsolute.Head.FullCutE2

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

/-- Under full third price every item is strictly smaller than two thirds. -/
theorem full_third_size_lt_two_thirds (I : Instance)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ)) (i : Label I) : I.size i < 2 / 3 := by
  classical
  by_cases hi : I.size i ≤ 1 / 2
  · linarith only [hi]
  obtain ⟨pack, hp⟩ := (opt_spec I).2.1
  let S := Finset.univ.filter fun j : Label I => pack j = pack i
  have hv : ∑ j ∈ S, I.size j ≤ 1 := hp (pack i)
  have hu : ∑ j ∈ S, priceUnits (1 / 3) (I.size j) = 3 := full_third_opt_units I pack hp hfull (pack i)
  obtain ⟨l, hls, m, hms, hlm, hl, hL, hM, hMu, hres⟩ :=
    full_third_row S I.size (fun a _ => I.size_pos a) hv hu
  have he : i = l := by
    by_contra hne
    have hsub : ({i, l} : Finset (Label I)) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨by simp [S], Finset.singleton_subset_iff.mpr hls⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
      (fun j _ _ => (I.size_pos j).le)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hs
    linarith only [hs, hv, hl, not_le.mp hi]
  exact he.symm ▸ hL

/-- The single old bin collects exactly the prefix price and the old-return
price, since every earlier receipt goes to that bin and no other. -/
theorem one_old_price (I : Instance) (π : Order I) (q : ℝ) (hold : oldCount I π q = 1) :
    (∑ j ∈ receipts I π 0 I.n, price q (I.size (π j))) = prefixPrice I π q + oldReturnPrice I π q := by
  classical
  let S := positions I (cutTime I π q)
  let T := Finset.univ.filter (fun j : Fin I.n => cutTime I π q ≤ j.val ∧ destAt I π j < oldCount I π q)
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (not_le_of_gt (mem_positions.mp hi)) (Finset.mem_filter.mp hj).2.1
  have he : receipts I π 0 I.n = S ∪ T := by
    ext i
    rw [mem_receipts, Finset.mem_union]
    change (i.val < I.n ∧ 0 = destAt I π i) ↔ i ∈ positions I (cutTime I π q) ∨ i ∈ T
    constructor
    · intro ⟨_, hi⟩
      by_cases hb : i.val < cutTime I π q
      · exact Or.inl (mem_positions.mpr hb)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_gt hb, by omega⟩)
    · rintro (hi | hi)
      · have hlt := mem_positions.mp hi
        have hmono := length_mono_between I π (by omega : i.val + 1 ≤ cutTime I π q) (cutTime_le I π q)
        have hd := destAt_lt I π i
        have hDest : destAt I π i < oldCount I π q := hd.trans_le hmono
        exact ⟨i.isLt, by omega⟩
      · have hDest := (Finset.mem_filter.mp hi).2.2
        exact ⟨i.isLt, by omega⟩
  rw [he, Finset.sum_union hdis]
  rfl

/-- If the first core is not sent to the sole old bin, it must open a bin.
In full third-price inputs it therefore rejects a load strictly above a third
before any price has been charged. -/
theorem one_old_reject_first_core_peak (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ)) (hold : oldCount I π (1 / 3) = 1)
    (j : Fin I.n) (hfirst : ∀ i : Fin I.n, i < j → I.size (π i) ≤ 1 / 3)
    (hreject : destAt I π j ≠ 0) (r : ℝ) (hr : 0 < r) :
    r / 3 < maxPrefix I π (1 / 3) r := by
  classical
  let b := destAt I π j
  have hnew : oldCount I π (1 / 3) ≤ b := by dsimp [b]; omega
  have hfinal : b < bins I π := (destAt_lt I π j).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)
  obtain ⟨i, hi, hcore, hmin⟩ := new_first_core I π (1 / 3) b hnew hfinal
  have hj : j ∈ receipts I π b I.n := mem_receipts.mpr ⟨j.isLt, rfl⟩
  have he : i = j := le_antisymm (hmin j hj) (le_of_not_gt (fun h => (not_lt_of_ge (hfirst i h)) hcore))
  subst i
  have hempty : receipts I π b j.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have h := mem_receipts.mp ha
    exact (not_le_of_gt h.1) (hmin a (mem_receipts.mpr ⟨a.isLt, h.2⟩))
  have hzero : preLoad I π j = 0 := by
    change load (stateAfter I π j.val) b = 0
    rw [load_eq_sum_receipts I π b j.val j.isLt.le, hempty, Finset.sum_empty]
  have hafter := cut_le_of_new_bin_receipt I π (1 / 3) b hnew j rfl
  have hlen := length_mono_between I π hafter j.isLt.le
  let acc : Fin (stateAfter I π j.val).length := ⟨0, by change oldCount I π (1 / 3) ≤ _ at hlen; omega⟩
  have hno := (target_eq_none_iff _ _).mp (target_none_of_preLoad_zero I π j hzero) acc
  have hL : (1 / 3 : ℝ) < (stateAfter I π j.val).get acc := by
    linarith only [hno, full_third_size_lt_two_thirds I hfull (π j)]
  have hsum : (stateAfter I π j.val).get acc ≤ ∑ i ∈ positions I j.val, I.size (π i) := by
    rw [← load_eq_get _ acc, load_eq_sum_receipts I π _ _ j.isLt.le]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_positions.mpr (mem_receipts.mp hi).1)
      (fun i _ _ => (I.size_pos (π i)).le)
  have hpeak := prefixIncrement_le_max I π (1 / 3) r j.isLt.le
  rw [prefixIncrement, Finset.sum_sub_distrib, ← Finset.mul_sum] at hpeak
  have hprice : (∑ i ∈ positions I j.val, price (1 / 3) (I.size (π i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [price, priceUnits, if_pos (hfirst i (mem_positions.mp hi))]
    norm_num
  rw [hprice, sub_zero] at hpeak
  have hx := mul_lt_mul_of_pos_left (hL.trans_le hsum) hr
  linarith only [hx, hpeak]

/-- The residue of a full-price single old bin: if the peak is less than the
rejection price, the first core must go to that bin, be medium, and be its
only core receipt. The projection predicates for other bins are separate. -/
theorem full_third_one_old_residue (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ))
    (htop : totalPrice I (1 / 3) + 1 ≤ (bins I π : ℝ)) (hold : oldCount I π (1 / 3) = 1)
    (j : Fin I.n) (hj : 1 / 3 < I.size (π j)) (hfirst : ∀ i : Fin I.n, i < j → I.size (π i) ≤ 1 / 3)
    (r : ℝ) (hr : 0 < r) (hpeak : maxPrefix I π (1 / 3) r ≤ r / 3) :
    destAt I π j = 0 ∧ I.size (π j) ≤ 1 / 2 ∧
      (∀ i : Fin I.n, destAt I π i = 0 → 1 / 3 < I.size (π i) → i = j) := by
  classical
  have hd : destAt I π j = 0 := by
    by_contra h
    exact (not_lt_of_ge hpeak) (one_old_reject_first_core_peak I π hfull hold j hfirst h r hr)
  let S := receipts I π 0 I.n
  let p (i : Fin I.n) := price (1 / 3) (I.size (π i))
  have hprice : (∑ i ∈ S, p i) ≤ 1 / 2 := by
    have hb := balance I π (1 / 3)
    rw [hold, Nat.cast_one] at hb
    have hp := one_old_price I π (1 / 3) hold
    change (∑ i ∈ S, p i) = _ at hp
    have hδ : debit I π (1 / 3) ≤ 1 / 2 := by
      rcases debit_eq_zero_or_half I π (1 / 3) with h | h
      · rw [h]; norm_num
      · exact h.le
    linarith only [hb, hp, hδ, htop]
  have hjS : j ∈ S := mem_receipts.mpr ⟨j.isLt, hd.symm⟩
  have hjp : 1 / 2 ≤ p j := half_le_price_of_core _ _ hj
  refine ⟨hd, ?_, ?_⟩
  · apply le_of_not_gt
    intro h
    have hpj : p j = 1 := by
      dsimp [p]
      rw [price, priceUnits, if_neg (not_le.mpr hj), if_neg (not_le.mpr h)]
      norm_num
    have hs := Finset.single_le_sum (f := p) (fun i _ => price_nonneg ..) hjS
    linarith only [hpj, hs, hprice]
  · intro i hi hcore
    by_contra hne
    have hiS : i ∈ S := mem_receipts.mpr ⟨i.isLt, hi.symm⟩
    have hsub : ({i, j} : Finset (Fin I.n)) ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hiS, Finset.singleton_subset_iff.mpr hjS⟩
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub (fun i _ _ => price_nonneg ..)
    rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hs
    have hpi : 1 / 2 ≤ p i := half_le_price_of_core _ _ hcore
    linarith only [hpi, hjp, hs, hprice]

private theorem one_old_new_units (I : Instance) (π : Order I) (q : ℝ)
    (hold : oldCount I π q = 1) :
    binUnits I π q 0 I.n + (∑ b ∈ newIndices I π q, binUnits I π q b I.n) =
      ∑ j : Fin I.n, priceUnits q (I.size (π j)) := by
  classical
  let d (i : Fin I.n) : Fin (bins I π) := ⟨destAt I π i, (destAt_lt I π i).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt i.isLt) le_rfl)⟩
  let u (b : ℕ) := binUnits I π q b I.n
  let p (i : Fin I.n) := priceUnits q (I.size (π i))
  have hfib (b : Fin (bins I π)) : u b.val = ∑ i : Fin I.n with d i = b, p i := by
    unfold u binUnits
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_receipts, i.isLt, true_and, Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  have hsum : (∑ b : Fin (bins I π), u b.val) = ∑ i, p i := by
    calc
      _ = ∑ b, ∑ i : Fin I.n with d i = b, p i := Finset.sum_congr rfl (fun b _ => hfib b)
      _ = _ := Finset.sum_fiberwise Finset.univ d p
  have hB : 0 < bins I π := by
    have h := length_mono_between I π (cutTime_le I π q) (le_refl I.n)
    change oldCount I π q ≤ bins I π at h
    omega
  have hset : insert 0 (newIndices I π q) = Finset.range (bins I π) := by
    ext b
    rw [Finset.mem_insert, newIndices, Finset.mem_Ico, Finset.mem_range, hold]
    omega
  rw [Fin.sum_univ_eq_sum_range, ← hset, Finset.sum_insert] at hsum
  · exact hsum
  · simp [newIndices, hold]

/-- At a full-price top run in the single-old residue, all other cores are
received by new bins; one of those bins is a bare medium, and every other
new bin receives two half-price units. -/
theorem one_old_suffix_saturated (I : Instance) (π : Order I)
    (htop : (bins I π : ℝ) = totalPrice I (1 / 3) + 1) (hold : oldCount I π (1 / 3) = 1)
    (j : Fin I.n) (hj : 1 / 3 < I.size (π j)) (hj' : I.size (π j) ≤ 1 / 2) (hjold : destAt I π j = 0)
    (huniq : ∀ i : Fin I.n, destAt I π i = 0 → 1 / 3 < I.size (π i) → i = j) :
    (∀ i : Fin I.n, i ≠ j → 1 / 3 < I.size (π i) →
      cutTime I π (1 / 3) ≤ i.val ∧ oldCount I π (1 / 3) ≤ destAt I π i) ∧
    ∃ b ∈ newIndices I π (1 / 3), ∃ a : Fin I.n,
      1 / 3 < I.size (π a) ∧ I.size (π a) ≤ 1 / 2 ∧ receipts I π b I.n = {a} ∧
      binUnits I π (1 / 3) b I.n = 1 ∧
      ∀ c ∈ newIndices I π (1 / 3), c ≠ b → binUnits I π (1 / 3) c I.n = 2 := by
  classical
  let q : ℝ := 1 / 3
  let N := newIndices I π q
  let u (b : ℕ) := binUnits I π q b I.n
  have hjrec : j ∈ receipts I π 0 I.n := mem_receipts.mpr ⟨j.isLt, hjold.symm⟩
  have hju : priceUnits q (I.size (π j)) = 1 := by
    rw [priceUnits, if_neg (not_le.mpr hj), if_pos hj']
  have hu₀ : u 0 = 1 := by
    change binUnits I π q 0 I.n = 1
    rw [binUnits, ← Finset.sum_erase_add _ _ hjrec, hju]
    suffices (∑ i ∈ (receipts I π 0 I.n).erase j, priceUnits q (I.size (π i))) = 0 by rw [this, zero_add]
    apply Finset.sum_eq_zero
    intro i hi
    have he := Finset.mem_erase.mp hi
    have hid : destAt I π i = 0 := (mem_receipts.mp he.2).2.symm
    have hsmall : I.size (π i) ≤ q := le_of_not_gt (fun hc => he.1 (huniq _ hid hc))
    rw [priceUnits, if_pos hsmall]
  refine ⟨?_, ?_⟩
  · intro i hne hi
    have hid : destAt I π i ≠ 0 := fun h => hne (huniq _ h hi)
    have hnew : oldCount I π q ≤ destAt I π i := by change oldCount I π q = 1 at hold; omega
    exact ⟨cut_le_of_new_bin_receipt I π q _ hnew i rfl, hnew⟩
  have hδ : debit I π q = 1 / 2 := by
    have hpsum : (∑ i ∈ receipts I π 0 I.n, price q (I.size (π i))) = 1 / 2 := by
      change (∑ i ∈ receipts I π 0 I.n, (priceUnits q (I.size (π i)) : ℝ) / 2) = _
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
      change (u 0 : ℝ) * 2⁻¹ = _
      rw [hu₀]; norm_num
    rw [one_old_price I π q hold] at hpsum
    have hb := balance I π q
    rw [hold, Nat.cast_one] at hb
    rcases debit_eq_zero_or_half I π q with h | h
    · linarith only [hb, hpsum, htop, h]
    · exact h
  let L := lowNew I π q
  have hL : L.card = 1 := by
    change (L.card : ℝ) / 2 = 1 / 2 at hδ
    exact_mod_cast (show (L.card : ℝ) = 1 by linarith only [hδ])
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hL
  have hbL : b ∈ L := by rw [hb]; simp
  have hbN : b ∈ N := (Finset.mem_filter.mp hbL).1
  have hblt : u b < 2 := (Finset.mem_filter.mp hbL).2
  obtain ⟨hbl, hbu⟩ := Finset.mem_Ico.mp hbN
  obtain ⟨a, ha, ha', hr, _⟩ := new_bare_medium_of_units_lt_two I π q b hbl hbu hblt
  have hub : u b = 1 := by
    change binUnits I π q b I.n = 1
    rw [binUnits, hr, Finset.sum_singleton, priceUnits, if_neg (not_le.mpr ha), if_pos ha']
  refine ⟨b, hbN, a, ha, ha', hr, hub, ?_⟩
  let R := N.erase b
  have hN : N.card = bins I π - 1 := by change (newIndices I π q).card = _; rw [newIndices, Nat.card_Ico, hold]
  have hR : R.card = bins I π - 2 := by rw [show R = _ by rfl, Finset.card_erase_of_mem hbN, hN]; omega
  have ht : (∑ i : Fin I.n, priceUnits q (I.size (π i))) + 2 = 2 * bins I π := by
    have hsum := Equiv.sum_comp π (fun i => price q (I.size i))
    simp only [price, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum] at hsum
    have hh := (show (∑ i : Label I, (priceUnits q (I.size i) : ℝ) / 2) = totalPrice I q from rfl)
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum] at hh
    exact_mod_cast (show (↑(∑ i : Fin I.n, priceUnits q (I.size (π i))) : ℝ) + 2 = 2 * ↑(bins I π) by
      linarith only [hsum, hh, htop])
  have hs : (∑ c ∈ R, u c) = 2 * R.card := by
    have hnew := one_old_new_units I π q hold
    change u 0 + (∑ c ∈ N, u c) = _ at hnew
    have her : (∑ c ∈ R, u c) + u b = ∑ c ∈ N, u c := Finset.sum_erase_add N u hbN
    have hB : 2 ≤ bins I π := by
      have hlo : oldCount I π q ≤ b := hbl
      omega
    omega
  have hlow (c : ℕ) (hc : c ∈ R) : 2 ≤ u c := by
    obtain ⟨hne, hcN⟩ := Finset.mem_erase.mp hc
    by_contra! h
    have hcL : c ∈ L := Finset.mem_filter.mpr ⟨hcN, h⟩
    rw [hb, Finset.mem_singleton] at hcL
    exact hne hcL
  intro c hc hne
  have hcR := Finset.mem_erase.mpr ⟨hne, hc⟩
  apply Nat.le_antisymm _ (hlow c hcR)
  by_contra! hgt
  have hlt : (∑ k ∈ R, (2 : ℕ)) < ∑ k ∈ R, u k := Finset.sum_lt_sum hlow ⟨c, hcR, hgt⟩
  simp [hs, mul_comm] at hlt

/-- The first core exists as soon as the price is positive. -/
theorem exists_first_core (I : Instance) (π : Order I) (q : ℝ) (hp : 0 < totalPrice I q) :
    ∃ j : Fin I.n, q < I.size (π j) ∧ ∀ i : Fin I.n, i < j → I.size (π i) ≤ q := by
  classical
  let S := Finset.univ.filter fun j : Fin I.n => q < I.size (π j)
  have hS : S.Nonempty := by
    by_contra hs
    have hz : (∑ j : Fin I.n, price q (I.size (π j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hq : I.size (π j) ≤ q := le_of_not_gt (fun hj => hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
      rw [price, priceUnits, if_pos hq]
      norm_num
    rw [Equiv.sum_comp π (fun a => price q (I.size a))] at hz
    exact (ne_of_gt hp) hz
  let j := S.min' hS
  have hj := Finset.min'_mem S hS
  exact ⟨j, (Finset.mem_filter.mp hj).2, fun i hi => le_of_not_gt (fun hc =>
    (not_le_of_gt hi) (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)))⟩

/-- In the single-old saturation residue, any new large opens its own bin.
This follows from its two units and the fact that each new bin is opened by a core. -/
theorem saturated_new_large_opens (I : Instance) (π : Order I)
    (hu : ∀ c ∈ newIndices I π (1 / 3), binUnits I π (1 / 3) c I.n ≤ 2)
    (i : Fin I.n) (hi : 1 / 2 < I.size (π i)) (hnew : oldCount I π (1 / 3) ≤ destAt I π i) :
    target (stateAfter I π i.val) (I.size (π i)) = none := by
  let b := destAt I π i
  have hB : b < bins I π := (destAt_lt I π i).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt i.isLt) le_rfl)
  have hb : b ∈ newIndices I π (1 / 3) := Finset.mem_Ico.mpr ⟨hnew, hB⟩
  obtain ⟨j, hj, hjcore, hmin⟩ := new_first_core I π (1 / 3) b hnew hB
  have hiR : i ∈ receipts I π b I.n := mem_receipts.mpr ⟨i.isLt, rfl⟩
  have he : i = j := by
    by_contra h
    exact third_no_large_and_other_core I π b (hu b hb) i j hiR hj h hi hjcore
  have hbefore : receipts I π b i.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j' hj'
    have h := mem_receipts.mp hj'
    exact (not_le_of_gt h.1) (he.symm ▸ hmin j' (mem_receipts.mpr ⟨j'.isLt, h.2⟩))
  apply target_none_of_preLoad_zero I π i
  change load (stateAfter I π i.val) b = 0
  rw [load_eq_sum_receipts I π b i.val i.isLt.le, hbefore, Finset.sum_empty]

end BFAbsolute.Head
