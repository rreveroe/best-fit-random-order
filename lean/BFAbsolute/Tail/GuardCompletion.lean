import BFAbsolute.Tail.GuardMoves

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut

/-- Final-price units are a prefix sum of actual nonnegative receipts. -/
theorem units_step_destination (I : Instance) (π : Order I) (j : Fin I.n) :
    binUnits I π (1 / 4) (destAt I π j) (j.val + 1) =
      binUnits I π (1 / 4) (destAt I π j) j.val + priceUnits (1 / 4) (itemSize I π j) := by
  classical
  unfold binUnits
  have he : receipts I π (destAt I π j) (j.val + 1) = insert j (receipts I π (destAt I π j) j.val) := by
    unfold receipts
    rw [positions_succ, Finset.filter_insert, if_pos rfl]
  rw [he, Finset.sum_insert (by simp), Nat.add_comm]

theorem prefix_units_le_three {I : Instance} {π : Order I} (b t : ℕ) (ht : t ≤ I.n) :
    binUnits I π (1 / 4) b t ≤ 3 := by
  apply row_units_le_three (receipts I π b t) (itemSize I π) _ le_rfl (fun i _ => I.size_pos _)
  have hp := atLoad_le_one I π b t
  unfold atLoad at hp
  rw [load_eq_sum_receipts I π b t ht] at hp
  exact hp

private theorem priceUnits_of_medium (x : ℝ) (h : Medium x) : priceUnits (1 / 4) x = 1 := by
  unfold priceUnits
  exact if_neg h.1.not_ge ▸ (if_pos h.2)

private theorem priceUnits_of_large (x : ℝ) (h : 1 / 2 < x) : priceUnits (1 / 4) x = 2 := by
  have hk : ¬x ≤ (1 / 4 : ℝ) := by linarith
  rw [priceUnits, if_neg hk, if_neg h.not_ge]

private theorem priceUnits_pos_of_core (x : ℝ) (h : 1 / 4 < x) : 0 < priceUnits (1 / 4) x := by
  by_cases h₀ : x ≤ 1 / 2
  · rw [priceUnits_of_medium x ⟨h, h₀⟩]; decide
  · rw [priceUnits_of_large x (lt_of_not_ge h₀)]; decide

/-- Every positive-load bin opened after the dust cut has a first core
already present, before the prefix time under consideration. -/
theorem first_core_in_new_prefix (I : Instance) (π : Order I) (b t : ℕ)
    (ht : t ≤ I.n) (hnew : oldAtCut I π ≤ b) (hpos : 0 < atLoad I π b t) :
    ∃ j ∈ receipts I π b t, 1 / 4 < itemSize I π j ∧ ∀ i ∈ receipts I π b I.n, j ≤ i := by
  have hb : b < bins I π := (index_of_load_pos hpos).trans_le (length_mono_between I π ht le_rfl)
  obtain ⟨j, hj, hc, hf⟩ := new_first_core I π (1 / 4) b hnew hb
  have hnon : (receipts I π b t).Nonempty := by
    by_contra h
    unfold atLoad at hpos
    rw [load_eq_sum_receipts I π b t ht, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hpos
    exact (lt_irrefl _) hpos
  obtain ⟨i, hi⟩ := hnon
  have hi' := mem_receipts.mp hi
  have hj' := hf i (mem_receipts.mpr ⟨hi'.1.trans_le ht, hi'.2⟩)
  exact ⟨j, mem_receipts.mpr ⟨lt_of_le_of_lt hj' hi'.1, (mem_receipts.mp hj).2⟩, hc, hf⟩

theorem new_positive_load_gt_quarter {I : Instance} {π : Order I} {b t : ℕ}
    (ht : t ≤ I.n) (hnew : oldAtCut I π ≤ b) (hpos : 0 < atLoad I π b t) : 1 / 4 < atLoad I π b t := by
  obtain ⟨j, hj, hsize, _⟩ := first_core_in_new_prefix I π b t ht hnew hpos
  unfold atLoad
  rw [load_eq_sum_receipts I π b t ht]
  exact hsize.trans_le (Finset.single_le_sum (fun a _ => (I.size_pos (π a)).le) hj)

theorem new_positive_units {I : Instance} {π : Order I} {b t : ℕ}
    (ht : t ≤ I.n) (hnew : oldAtCut I π ≤ b) (hpos : 0 < atLoad I π b t) : 0 < binUnits I π (1 / 4) b t := by
  obtain ⟨j, hj, hsize, _⟩ := first_core_in_new_prefix I π b t ht hnew hpos
  exact (priceUnits_pos_of_core _ hsize).trans_le
    (Finset.single_le_sum (fun a _ => Nat.zero_le (priceUnits (1 / 4) (itemSize I π a))) hj)

/-- A new bin with less than full one-unit price in any prefix is still a bare
medium if it has opened. In particular an above-half new recipient already
carries at least two half-price units. -/
theorem new_units_lt_two_load_le_half {I : Instance} {π : Order I} {b t : ℕ}
    (ht : t ≤ I.n) (hnew : oldAtCut I π ≤ b) (hprice : binUnits I π (1 / 4) b t < 2) :
    atLoad I π b t ≤ 1 / 2 := by
  classical
  by_cases hpos : 0 < atLoad I π b t
  · obtain ⟨j, hj, hc, hfirst⟩ := first_core_in_new_prefix I π b t ht hnew hpos
    obtain ⟨hjt, hjb⟩ := mem_receipts.mp hj
    let S := receipts I π b t
    have hsum : ∑ i ∈ S, priceUnits (1 / 4) (itemSize I π i) < 2 := hprice
    have h1 : priceUnits (1 / 4) (itemSize I π j) = 1 := by
      have hp := priceUnits_pos_of_core _ hc
      have hle : priceUnits (1 / 4) (itemSize I π j) ≤ ∑ i ∈ S, priceUnits (1 / 4) (itemSize I π i) :=
        Finset.single_le_sum (fun a _ => Nat.zero_le (priceUnits (1 / 4) (itemSize I π a))) hj
      omega
    have hmedium : itemSize I π j ≤ 1 / 2 := by
      by_contra! hlarge
      rw [priceUnits_of_large _ hlarge] at h1
      omega
    have hzero : atLoad I π b j.val = 0 := by
      have hempty : receipts I π b j.val = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi₀, hi₁⟩ := mem_receipts.mp hi
        have hn := hfirst i (mem_receipts.mpr ⟨i.isLt, hi₁⟩)
        exact (not_lt_of_ge hn) hi₀
      unfold atLoad
      rw [load_eq_sum_receipts I π b j.val j.isLt.le, hempty, Finset.sum_empty]
    have hload : atLoad I π b (j.val + 1) = itemSize I π j := by
      rw [atLoad_succ, if_pos hjb, hzero, zero_add]
    have hunpaid (i : Fin I.n) (hi : j.val + 1 ≤ i.val) (hit : i.val < t) (hib : b = destAt I π i) :
        itemSize I π i ≤ 1 / 4 := by
      by_contra! hsmall
      have hij : i ≠ j := by intro h; subst i; omega
      have hs : ({j, i} : Finset (Fin I.n)) ⊆ S := by
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hj, mem_receipts.mpr ⟨hit, hib⟩⟩
      have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => priceUnits (1 / 4) (itemSize I π a))
        hs (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert (by simpa using Ne.symm hij), Finset.sum_singleton, h1] at he
      have hp := priceUnits_pos_of_core _ hsmall
      change 1 + priceUnits (1 / 4) (itemSize I π i) ≤ ∑ a ∈ S, priceUnits (1 / 4) (itemSize I π a) at he
      omega
    have hcut := cut_le_of_new_bin_receipt I π (1 / 4) b hnew j hjb
    have he := low_stays_until_core (I := I) (π := π) b (hcut.trans (Nat.le_succ _)) (Nat.succ_le_of_lt hjt) ht
      (by rw [hload]; exact hmedium) hunpaid
    rw [he, hload]
    exact hmedium
  · linarith only [le_of_not_gt hpos]

/-- A core placement that takes a post-cut bin to three price units. -/
def Completion (I : Instance) (π : Order I) (j : Fin I.n) : Prop :=
  dustCut I π ≤ j.val ∧ 1 / 4 < itemSize I π j ∧ oldAtCut I π ≤ destAt I π j ∧
    binUnits I π (1 / 4) (destAt I π j) (j.val + 1) = 3

theorem completes_above_half {I : Instance} {π : Order I} (j : Fin I.n) (hj : dustCut I π ≤ j.val)
    (hc : 1 / 4 < itemSize I π j) (hnew : oldAtCut I π ≤ destAt I π j) (hload : 1 / 2 < preLoad I π j) :
    Completion I π j := by
  refine ⟨hj, hc, hnew, ?_⟩
  have hu : 2 ≤ binUnits I π (1 / 4) (destAt I π j) j.val := by
    by_contra! h
    exact (not_lt_of_ge (new_units_lt_two_load_le_half j.isLt.le hnew h)) hload
  have htop := prefix_units_le_three (I := I) (π := π) (destAt I π j) (j.val + 1) j.isLt
  rw [units_step_destination] at htop ⊢
  have hp := priceUnits_pos_of_core _ hc
  omega

theorem completes_large_with_recipient {I : Instance} {π : Order I} (j : Fin I.n) (hj : dustCut I π ≤ j.val)
    (hc : 1 / 2 < itemSize I π j) (hnew : oldAtCut I π ≤ destAt I π j) (hload : 0 < preLoad I π j) :
    Completion I π j := by
  refine ⟨hj, by linarith only [hc], hnew, ?_⟩
  have hu := new_positive_units j.isLt.le hnew hload
  have htop := prefix_units_le_three (I := I) (π := π) (destAt I π j) (j.val + 1) j.isLt
  rw [units_step_destination, priceUnits_of_large _ hc] at htop ⊢
  omega

end BFAbsolute.Tail
