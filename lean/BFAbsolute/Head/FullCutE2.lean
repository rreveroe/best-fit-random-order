import BFAbsolute.Head.FullCut

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

noncomputable section

/-- Large arrival positions among the supplied positions. -/
def thirdLargePositions (I : Instance) (π : Order I) (S : Finset (Fin I.n)) : Finset (Fin I.n) :=
  S.filter fun j => 1 / 2 < I.size (π j)

/-- Medium arrival positions among the supplied positions, for third pricing. -/
def thirdMediumPositions (I : Instance) (π : Order I) (S : Finset (Fin I.n)) : Finset (Fin I.n) :=
  S.filter fun j => 1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2

/-- The core projection partitions exactly into the large and medium positions. -/
theorem third_core_positions_eq_union (I : Instance) (π : Order I) (S : Finset (Fin I.n)) :
    S.filter (fun j => 1 / 3 < I.size (π j)) =
      thirdLargePositions I π S ∪ thirdMediumPositions I π S := by
  ext j
  simp only [thirdLargePositions, thirdMediumPositions, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hj, hsize⟩
    rcases le_or_gt (I.size (π j)) (1 / 2) with hm | hl
    · exact Or.inr ⟨hj, hsize, hm⟩
    · exact Or.inl ⟨hj, hl⟩
  · rintro (⟨hj, hl⟩ | ⟨hj, hm, _⟩)
    · exact ⟨hj, by linarith only [hl]⟩
    · exact ⟨hj, hm⟩

private theorem third_prefix_units (I : Instance) (π : Order I)
    (h : prefixPrice I π (1 / 3) = 3 / 2) :
    (∑ j ∈ positions I (cutTime I π (1 / 3)), priceUnits (1 / 3) (I.size (π j))) = 3 := by
  rw [third_prefixPrice_eq_half_units] at h
  exact_mod_cast (show (↑(∑ j ∈ positions I (cutTime I π (1 / 3)),
    priceUnits (1 / 3) (I.size (π j))) : ℝ) = 3 by linarith only [h])

/-- A one-and-a-half-price prefix has one large and one medium (either
order), or three media. This counts distinct actual arrivals, not sizes. -/
theorem full_third_E2_prefix_types (I : Instance) (π : Order I)
    (hprice : prefixPrice I π (1 / 3) = 3 / 2) :
    let S := positions I (cutTime I π (1 / 3))
    let L := thirdLargePositions I π S
    let M := thirdMediumPositions I π S
    (L.card = 1 ∧ M.card = 1) ∨ (L.card = 0 ∧ M.card = 3) := by
  exact full_row_types (positions I (cutTime I π (1 / 3))) (fun j => I.size (π j))
    (1 / 3) (by norm_num) (third_prefix_units I π hprice)

/-- After the cut, no core may enter an old bin when the old return price is
zero. This is a per-arrival statement in the original BF clock. -/
theorem third_suffix_core_new (I : Instance) (π : Order I)
    (hreturn : oldReturnPrice I π (1 / 3) = 0) (j : Fin I.n)
    (hj : cutTime I π (1 / 3) ≤ j.val) (hcore : 1 / 3 < I.size (π j)) :
    oldCount I π (1 / 3) ≤ destAt I π j := by
  by_contra! hold
  have hpay : oldReturnPrice I π (1 / 3) < 1 / 2 := by rw [hreturn]; norm_num
  exact (not_le_of_gt hcore) (dust_of_oldReturnPrice_lt_half I π (1 / 3) hpay j hj hold)

private theorem third_newUnits_eq_suffix (I : Instance) (π : Order I)
    (hreturn : oldReturnPrice I π (1 / 3) = 0) :
    (∑ b ∈ newIndices I π (1 / 3), binUnits I π (1 / 3) b I.n) =
      ∑ j : Fin I.n with cutTime I π (1 / 3) ≤ j.val, priceUnits (1 / 3) (I.size (π j)) := by
  classical
  let S := (Finset.univ : Finset (Fin I.n)).filter fun j => cutTime I π (1 / 3) ≤ j.val
  let T := S.filter fun j => oldCount I π (1 / 3) ≤ destAt I π j
  let N := newIndices I π (1 / 3)
  let u (j : Fin I.n) := priceUnits (1 / 3) (I.size (π j))
  have hmap (j : Fin I.n) (hj : j ∈ T) : destAt I π j ∈ N := by
    have hle := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Ico.mpr ⟨hle, (destAt_lt I π j).trans_le
      (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)⟩
  change (∑ b ∈ N, binUnits I π (1 / 3) b I.n) = ∑ j ∈ S, u j
  calc
    _ = ∑ j ∈ T, u j := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap u]
      apply Finset.sum_congr rfl
      intro b hb
      have hl := (Finset.mem_Ico.mp hb).1
      have hr : receipts I π b I.n = T.filter (fun j => destAt I π j = b) := by
        ext j
        simp only [mem_receipts, j.isLt, true_and, T, S, Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro rfl
          exact ⟨⟨cut_le_of_new_bin_receipt I π (1 / 3) (destAt I π j) hl j rfl, hl⟩, rfl⟩
        · exact fun h => h.2.symm
      rw [binUnits, hr]
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hS hT
      have ha : cutTime I π (1 / 3) ≤ j.val := (Finset.mem_filter.mp hS).2
      have ho : ¬ oldCount I π (1 / 3) ≤ destAt I π j :=
        fun h => hT (Finset.mem_filter.mpr ⟨hS, h⟩)
      have hpay : oldReturnPrice I π (1 / 3) < 1 / 2 := by rw [hreturn]; norm_num
      have hd := dust_of_oldReturnPrice_lt_half I π (1 / 3) hpay j ha (lt_of_not_ge ho)
      change priceUnits (1 / 3) (I.size (π j)) = 0
      rw [priceUnits, if_pos hd]

/-- The eight newly opened bins take exactly fifteen half-price units in the
six-box E2 residue. The identity uses the actual receipt destinations. -/
theorem full_third_E2_new_units_total (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hpre : prefixPrice I π (1 / 3) = 3 / 2)
    (hreturn : oldReturnPrice I π (1 / 3) = 0) :
    (∑ b ∈ newIndices I π (1 / 3), binUnits I π (1 / 3) b I.n) = 15 := by
  classical
  rw [third_newUnits_eq_suffix I π hreturn]
  let u (j : Fin I.n) := priceUnits (1 / 3) (I.size (π j))
  have hall : (∑ j, u j) = 18 := by
    have hp : (∑ j, (u j : ℝ) / 2) = 9 := by
      change (∑ j : Fin I.n, price (1 / 3) (I.size (π j))) = 9
      rw [Equiv.sum_comp π (fun a => price (1 / 3) (I.size a))]
      exact hfull
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum] at hp
    exact_mod_cast (show (↑(∑ j, u j) : ℝ) = 18 by linarith only [hp])
  have hsplit : (∑ j ∈ positions I (cutTime I π (1 / 3)), u j) +
      (∑ j : Fin I.n with cutTime I π (1 / 3) ≤ j.val, u j) = ∑ j, u j := by
    simpa only [positions, not_lt] using
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin I.n)))
        (p := fun j => j.val < cutTime I π (1 / 3)) (f := u))
  have hPre : (∑ j ∈ positions I (cutTime I π (1 / 3)), u j) = 3 := third_prefix_units I π hpre
  change (∑ j : Fin I.n with cutTime I π (1 / 3) ≤ j.val, u j) = 15
  omega

/-- Saturation for the actual E2 suffix bins: one bin consists of a single
medium, and every other newly opened bin has exactly two half-price units. -/
theorem full_third_E2_suffix_saturated (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hB : bins I π = 10)
    (hold : oldCount I π (1 / 3) = 2) (hpre : prefixPrice I π (1 / 3) = 3 / 2)
    (hreturn : oldReturnPrice I π (1 / 3) = 0) (hdebit : debit I π (1 / 3) = 1 / 2) :
    ∃ b ∈ newIndices I π (1 / 3), ∃ j : Fin I.n,
      1 / 3 < I.size (π j) ∧ I.size (π j) ≤ 1 / 2 ∧
      receipts I π b I.n = {j} ∧ binUnits I π (1 / 3) b I.n = 1 ∧
      ∀ c ∈ newIndices I π (1 / 3), c ≠ b → binUnits I π (1 / 3) c I.n = 2 := by
  classical
  let N := newIndices I π (1 / 3)
  let L := lowNew I π (1 / 3)
  let u (b : ℕ) := binUnits I π (1 / 3) b I.n
  have hL : L.card = 1 := by
    change (L.card : ℝ) / 2 = 1 / 2 at hdebit
    exact_mod_cast (show (L.card : ℝ) = 1 by linarith only [hdebit])
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hL
  have hbL : b ∈ L := by rw [hb]; simp
  have hbN : b ∈ N := (Finset.mem_filter.mp hbL).1
  have hblt : u b < 2 := (Finset.mem_filter.mp hbL).2
  obtain ⟨hbl, hbu⟩ := Finset.mem_Ico.mp hbN
  obtain ⟨j, hj, hj', hr, _⟩ := new_bare_medium_of_units_lt_two I π (1 / 3) b hbl hbu hblt
  have hub : u b = 1 := by
    change binUnits I π (1 / 3) b I.n = 1
    rw [binUnits, hr, Finset.sum_singleton, priceUnits,
      if_neg (not_le.mpr hj), if_pos hj']
  refine ⟨b, hbN, j, hj, hj', hr, hub, ?_⟩
  let R := N.erase b
  have hN : N.card = 8 := by
    change (newIndices I π (1 / 3)).card = 8
    rw [newIndices, Nat.card_Ico, hB, hold]
  have hR : R.card = 7 := by simp [R, Finset.card_erase_of_mem hbN, hN]
  have ht : (∑ c ∈ N, u c) = 15 := full_third_E2_new_units_total I π hfull hpre hreturn
  have hs : (∑ c ∈ R, u c) = 14 := by
    have he : (∑ c ∈ R, u c) + u b = ∑ c ∈ N, u c := Finset.sum_erase_add N u hbN
    omega
  have hl (c : ℕ) (hc : c ∈ R) : 2 ≤ u c := by
    obtain ⟨hne, hcN⟩ := Finset.mem_erase.mp hc
    by_contra! hlt
    have hcL : c ∈ L := Finset.mem_filter.mpr ⟨hcN, hlt⟩
    rw [hb, Finset.mem_singleton] at hcL
    exact hne hcL
  intro c hc hne
  have hcR := Finset.mem_erase.mpr ⟨hne, hc⟩
  apply Nat.le_antisymm _ (hl c hcR)
  by_contra! hgt
  have hlt : (∑ k ∈ R, (2 : ℕ)) < ∑ k ∈ R, u k :=
    Finset.sum_lt_sum hl ⟨c, hcR, hgt⟩
  simp [hs, hR] at hlt

private theorem third_add_receipt_units_le (I : Instance) (π : Order I) (b : ℕ) (j k : Fin I.n)
    (hj : j ∈ receipts I π b I.n) (hk : k ∈ receipts I π b I.n) (hne : j ≠ k) :
    priceUnits (1 / 3) (I.size (π j)) + priceUnits (1 / 3) (I.size (π k)) ≤
      binUnits I π (1 / 3) b I.n := by
  have hsub : ({j, k} : Finset (Fin I.n)) ⊆ receipts I π b I.n := by
    simp [Finset.insert_subset_iff, hj, hk]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => priceUnits (1 / 3) (I.size (π i)))
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hle
  exact hle

private theorem third_large_units (x : ℝ) (h : 1 / 2 < x) : priceUnits (1 / 3) x = 2 := by
  have hn : ¬ x ≤ (1 / 3 : ℝ) := by linarith only [h]
  rw [priceUnits, if_neg hn, if_neg (not_le.mpr h)]

private theorem third_core_units_pos (x : ℝ) (h : 1 / 3 < x) : 0 < priceUnits (1 / 3) x := by
  rw [priceUnits, if_neg (not_le.mpr h)]
  split <;> omega

/-- A bin with price at most one cannot contain both a large item and any
other core. Applied to the E2 suffix, this excludes actual LM placements. -/
theorem third_no_large_and_other_core (I : Instance) (π : Order I) (b : ℕ)
    (hunits : binUnits I π (1 / 3) b I.n ≤ 2) (j k : Fin I.n)
    (hj : j ∈ receipts I π b I.n) (hk : k ∈ receipts I π b I.n) (hne : j ≠ k)
    (hlarge : 1 / 2 < I.size (π j)) (hcore : 1 / 3 < I.size (π k)) : False := by
  have hsum := third_add_receipt_units_le I π b j k hj hk hne
  rw [third_large_units _ hlarge] at hsum
  have hpos := third_core_units_pos _ hcore
  omega

/-- E2's actual suffix core placements cannot create a large-medium bin. -/
theorem full_third_E2_suffix_no_large_medium (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hB : bins I π = 10)
    (hold : oldCount I π (1 / 3) = 2) (hpre : prefixPrice I π (1 / 3) = 3 / 2)
    (hreturn : oldReturnPrice I π (1 / 3) = 0) (hdebit : debit I π (1 / 3) = 1 / 2)
    (j k : Fin I.n) (hj : cutTime I π (1 / 3) ≤ j.val)
    (hlarge : 1 / 2 < I.size (π j)) (hmed : 1 / 3 < I.size (π k))
    (hmed' : I.size (π k) ≤ 1 / 2) : destAt I π j ≠ destAt I π k := by
  intro he
  obtain ⟨b, _, _, _, _, _, hub, hu⟩ := full_third_E2_suffix_saturated I π hfull hB hold hpre hreturn hdebit
  let c := destAt I π j
  have hc₀ : oldCount I π (1 / 3) ≤ c := third_suffix_core_new I π hreturn j hj (by linarith only [hlarge])
  have hc₁ : c < bins I π := (destAt_lt I π j).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)
  have hc : c ∈ newIndices I π (1 / 3) := Finset.mem_Ico.mpr ⟨hc₀, hc₁⟩
  have hcu : binUnits I π (1 / 3) c I.n ≤ 2 := by
    by_cases hb : c = b
    · rw [hb, hub]; omega
    · exact (hu c hc hb).le
  have hne : j ≠ k := by intro hjk; rw [hjk] at hlarge; exact (not_lt_of_ge hmed') hlarge
  exact third_no_large_and_other_core I π c hcu j k
    (mem_receipts.mpr ⟨j.isLt, rfl⟩) (mem_receipts.mpr ⟨k.isLt, he⟩) hne hlarge hmed

/-- In E2 every suffix large opens a new bin. A bin newly opened at the cut
has a core first receipt, and its price budget cannot fit a preceding core
in addition to the large. -/
theorem full_third_E2_suffix_large_opens (I : Instance) (π : Order I)
    (hfull : totalPrice I (1 / 3) = 9) (hB : bins I π = 10)
    (hold : oldCount I π (1 / 3) = 2) (hpre : prefixPrice I π (1 / 3) = 3 / 2)
    (hreturn : oldReturnPrice I π (1 / 3) = 0) (hdebit : debit I π (1 / 3) = 1 / 2)
    (j : Fin I.n) (hj : cutTime I π (1 / 3) ≤ j.val)
    (hlarge : 1 / 2 < I.size (π j)) :
    target (stateAfter I π j.val) (I.size (π j)) = none := by
  obtain ⟨b, _, _, _, _, _, hub, hu⟩ := full_third_E2_suffix_saturated I π hfull hB hold hpre hreturn hdebit
  let c := destAt I π j
  have hc₀ : oldCount I π (1 / 3) ≤ c := third_suffix_core_new I π hreturn j hj (by linarith only [hlarge])
  have hc₁ : c < bins I π := (destAt_lt I π j).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)
  have hc : c ∈ newIndices I π (1 / 3) := Finset.mem_Ico.mpr ⟨hc₀, hc₁⟩
  have hcu : binUnits I π (1 / 3) c I.n ≤ 2 := by
    by_cases hb : c = b
    · rw [hb, hub]; omega
    · exact (hu c hc hb).le
  obtain ⟨k, hk, hcore, hfirst⟩ := new_first_core I π (1 / 3) c hc₀ hc₁
  have hjk : j = k := by
    by_contra hne
    exact third_no_large_and_other_core I π c hcu j k
      (mem_receipts.mpr ⟨j.isLt, rfl⟩) hk hne hlarge hcore
  have hempty : receipts I π c j.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨ht, hd⟩ := mem_receipts.mp hi
    exact (not_lt_of_ge (hjk.symm ▸ hfirst i (mem_receipts.mpr ⟨i.isLt, hd⟩))) ht
  apply target_none_of_preLoad_zero
  change load (stateAfter I π j.val) c = 0
  rw [load_eq_sum_receipts I π c j.val j.isLt.le, hempty, Finset.sum_empty]

end

end BFAbsolute.Head
