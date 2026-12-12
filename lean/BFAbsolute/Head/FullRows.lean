import BFAbsolute.Cut.Price

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

/-- Under third pricing a full-price feasible row is an LM pair with strictly
less than one sixth total residual volume. -/
theorem full_third_row {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hv : ∑ i ∈ s, x i ≤ 1)
    (hp : ∑ i ∈ s, priceUnits (1 / 3) (x i) = 3) :
    ∃ l ∈ s, ∃ m ∈ s, l ≠ m ∧ 1 / 2 < x l ∧ x l < 2 / 3 ∧
      1 / 3 < x m ∧ x m ≤ 1 / 2 ∧ (∑ i ∈ (s.erase l).erase m, x i) < 1 / 6 := by
  let L := s.filter fun i => 1 / 2 < x i
  let M := s.filter fun i => 1 / 3 < x i ∧ x i ≤ 1 / 2
  have hc : (L.card = 1 ∧ M.card = 1) ∨ (L.card = 0 ∧ M.card = 3) :=
    full_row_types s x (1 / 3) (by norm_num) hp
  have hM3 : M.card ≠ 3 := by
    intro h
    have hex : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hex
    have hsub : M ⊆ s := Finset.filter_subset _ _
    have hg : (∑ j ∈ M, (1 / 3 : ℝ)) < ∑ j ∈ M, x j :=
      Finset.sum_lt_sum (fun j hj => ((Finset.mem_filter.mp hj).2.1 : 1 / 3 < x j).le)
        ⟨i, hi, (Finset.mem_filter.mp hi).2.1⟩
    have hb : (∑ j ∈ M, x j) ≤ ∑ j ∈ s, x j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => (hx j hj).le)
    rw [Finset.sum_const, h] at hg
    norm_num at hg
    linarith only [hg, hb, hv]
  rcases hc with ⟨hL, hM⟩ | ⟨_, hM⟩
  · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hL
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hM
    have hlin : l ∈ L := by simp [hl]
    have hmin : m ∈ M := by simp [hm]
    obtain ⟨hls, hlarge⟩ := Finset.mem_filter.mp hlin
    obtain ⟨hms, hmedium, hmHalf⟩ := Finset.mem_filter.mp hmin
    have hlm : l ≠ m := by
      intro h
      rw [h] at hlarge
      exact (not_lt_of_ge hmHalf) hlarge
    have herase : m ∈ s.erase l := Finset.mem_erase.mpr ⟨Ne.symm hlm, hms⟩
    have hsum₁ := Finset.sum_erase_add s x hls
    have hsum₂ := Finset.sum_erase_add (s.erase l) x herase
    have hres := Finset.sum_nonneg (s := (s.erase l).erase m) (f := x)
      (fun i hi => (hx i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).le)
    exact ⟨l, hls, m, hms, hlm, hlarge, by linarith, hmedium, hmHalf, by linarith⟩
  · exact (hM3 hM).elim

/-- For a fixed optimal assignment at full third-price, each row takes exactly three units. -/
theorem full_third_opt_units (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1)
    (h : totalPrice I (1 / 3) = (3 / 2) * (opt I : ℝ)) (j : Fin (opt I)) :
    (∑ i : Label I with f i = j, priceUnits (1 / 3) (I.size i)) = 3 := by
  let u (r : Fin (opt I)) := ∑ i : Label I with f i = r, priceUnits (1 / 3) (I.size i)
  have hub (r : Fin (opt I)) : u r ≤ 3 :=
    row_units_le_three _ I.size _ (by norm_num) (fun a _ => I.size_pos a) (hf r)
  by_contra hne
  change u j ≠ 3 at hne
  have hj : u j < 3 := lt_of_le_of_ne (hub j) hne
  have hs : ∑ r, u r < ∑ _ : Fin (opt I), 3 :=
    Finset.sum_lt_sum (fun r _ => hub r) ⟨j, Finset.mem_univ j, hj⟩
  have hF : ∑ r, u r = ∑ i : Label I, priceUnits (1 / 3) (I.size i) :=
    Finset.sum_fiberwise Finset.univ f (fun i => priceUnits (1 / 3) (I.size i))
  rw [hF] at hs
  have hn : (∑ _ : Fin (opt I), (3 : ℕ)) = opt I * 3 := by simp
  rw [hn] at hs
  have hR : (↑(∑ i : Label I, priceUnits (1 / 3) (I.size i)) : ℝ) < (opt I : ℝ) * 3 := by
    exact_mod_cast hs
  have he : totalPrice I (1 / 3) = (↑(∑ i : Label I, priceUnits (1 / 3) (I.size i)) : ℝ) / 2 := by
    simp only [totalPrice, price, Nat.cast_sum, div_eq_mul_inv, ← Finset.sum_mul]
  rw [he] at h
  linarith only [h, hR]

end BFAbsolute.Head
