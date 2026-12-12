import BFAbsolute.Head.DosaSgallStructureD2
import BFAbsolute.Head.DosaSgallSevenVolume

/-! Low-alpha volume restrictions in Appendix D, Case 3. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} {n : ℕ}

private theorem d3_sum_const_le {α : Type*} (S : Finset α) (f : α → ℝ) {q : ℝ}
    (h : ∀ a ∈ S, q ≤ f a) : (S.card : ℝ) * q ≤ ∑ a ∈ S, f a := by
  calc
    _ = ∑ _ ∈ S, q := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

/-- Actual volume of three, four, or five rank-four regular bins. Each
predecessor is paired with a different actual medium receipt of the latest
bin. The remaining medium receipts contribute another sixth each. -/
theorem d3_rank_four_volume {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (S : Finset (Fin (n + 1)))
    (hlo : 2 ≤ S.card) (hhi : S.card ≤ 5)
    (hrank : ∀ i ∈ S, (d1Medium I π (C i)).card = 4) :
    ((S.card : ℝ) - 1) + (5 - (S.card : ℝ)) / 6 < ∑ i ∈ S, bfLoad I π (C i) := by
  classical
  have hS := Finset.card_pos.mp (by omega : 0 < S.card)
  let t := S.max' hS
  have ht : t ∈ S := Finset.max'_mem _ _
  let P := S.erase t
  let M := d1Medium I π (C t)
  have hP : P.card + 1 = S.card := Finset.card_erase_add_one ht
  have hM : M.card = 4 := hrank t ht
  obtain ⟨T, hTM, hT⟩ := Finset.exists_subset_card_eq (show P.card ≤ M.card by omega)
  let e : P ≃ T := Finset.equivOfCardEq hT.symm
  have hp (i : P) : 1 < bfLoad I π (C i.val) + I.size (π (e i).val) := by
    have hi : i.val < t := lt_of_le_of_ne (Finset.le_max' S i.val (Finset.mem_of_mem_erase i.property))
      (Finset.mem_erase.mp i.property).1
    obtain ⟨c, d, he⟩ := h.ordered_edges i.val t hi
    have hR := (d1_medium_refusal he (hTM (e i).property)).2
    linarith
  have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
  letI : Nonempty P := ⟨⟨hPne.choose, hPne.choose_spec⟩⟩
  have hpSum : (P.card : ℝ) <
      (∑ i ∈ P, bfLoad I π (C i)) + ∑ j ∈ T, I.size (π j) := by
    have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset P).Nonempty)
      (fun i _ => hp i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one,
      Finset.sum_add_distrib] at hs
    rw [e.sum_comp (fun j : T => I.size (π j.val)),
      Finset.sum_coe_sort P (fun i => bfLoad I π (C i)),
      Finset.sum_coe_sort T (fun j => I.size (π j))] at hs
    exact hs
  have hleft : (M \ T).card + T.card = M.card := Finset.card_sdiff_add_card_eq_card hTM
  have hleftR : ((M \ T).card : ℝ) + (P.card : ℝ) = 4 := by
    exact_mod_cast (show (M \ T).card + P.card = 4 by omega)
  have hsz (j : Fin I.n) (hj : j ∈ M \ T) : (1 / 6 : ℝ) ≤ I.size (π j) :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.le
  have hlSum := d3_sum_const_le (M \ T) (fun j => I.size (π j)) hsz
  have hdecomp := Finset.sum_sdiff hTM (f := fun j => I.size (π j))
  have hfinal : (∑ j ∈ M, I.size (π j)) ≤ bfLoad I π (C t) := by
    rw [bfLoad, load_eq_sum_receipts I π _ _ le_rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (I.size_pos (π j)).le)
  have hel := Finset.sum_erase_add S (fun i => bfLoad I π (C i)) ht
  have hP' : (P.card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hP
  linarith

/-- Extract `m` actual final bins from the D.2 eligible rank-four edges. -/
theorem d3_choose_rank_four {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n)) {m : ℕ}
    (hlo : 2 ≤ m) (hhi : m ≤ 5) (hm : m ≤ (d2Rank4 (π := π) C E mark).card) :
    ∃ A : Finset (Fin (bins I π)), A.card = m ∧
      (∀ a ∈ A, ∃ i : Fin n, i ∈ d2Rank4 (π := π) C E mark ∧ C i.succ = a) ∧
      ((m : ℝ) - 1) + (5 - (m : ℝ)) / 6 < ∑ a ∈ A, bfLoad I π a := by
  classical
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hm
  let f : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, fun i j he => by
    have h' := congrArg Fin.val he
    exact Fin.ext (by change i.val + 1 = j.val + 1 at h'; omega)⟩
  let R := S.map f
  have hR : R.card = m := by simp [R, hcard]
  have hrank (i) (hi : i ∈ R) : (d1Medium I π (C i)).card = 4 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp (hS hj)).2.2
  have hvol := d3_rank_four_volume h R (by omega) (by omega) hrank
  rw [hR] at hvol
  refine ⟨R.map C, by simpa only [Finset.card_map] using hR, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, ha⟩ := Finset.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact ⟨j, hS hj, ha⟩
  · simpa only [Finset.sum_map, Function.comp_apply] using hvol

private theorem d3_card_rest (A : Finset (Fin (bins I π))) :
    (Finset.univ \ A).card + A.card = bins I π := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)

private theorem d3_volume_rest (A : Finset (Fin (bins I π))) :
    (∑ b ∈ A, bfLoad I π b) + (∑ b ∈ Finset.univ \ A, bfLoad I π b) = volume I := by
  classical
  rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
  exact sum_all_final_loads I π

/-- Every earlier regular bin exceeds the common average by the light
terminal offset; any additional big bin satisfies the same weak bound. -/
theorem d3_regular_big_high {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (V : Finset (Fin (bins I π)))
    (hV : ∀ b ∈ V, (∃ i, C i = b) ∨ 5 / 6 ≤ bfLoad I π b)
    {x : ℝ} (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    {b : Fin (bins I π)} (hb : b ∈ V) (hne : b ≠ C (Fin.last n)) :
    2 / 3 + x ≤ bfLoad I π b := by
  rcases hV b hb with ⟨i, rfl⟩ | hbig
  · have hi : i.val ≠ n := fun he => hne (congrArg C (Fin.ext he))
    have hlt : i < Fin.last n := by change i.val < n; have := i.isLt; omega
    obtain ⟨c, d, he⟩ := h.ordered_edges i (Fin.last n) hlt
    exact (d1_prior_load_from_light he hlight).le
  · linarith

/-- Any subset of at least three regular or big bins, apart from a possible
single light terminal, averages at least two thirds. Two earlier-bin offsets
suffice to compensate for that terminal. -/
theorem d3_cover_subset_volume (V : Finset (Fin (bins I π))) (last : Fin (bins I π)) {x : ℝ}
    (hx : 0 ≤ x) (hlast : bfLoad I π last = 2 / 3 - 2 * x)
    (hV : ∀ b ∈ V, b ≠ last → 2 / 3 + x ≤ bfLoad I π b)
    (T : Finset (Fin (bins I π))) (hTV : T ⊆ V) (hT : 3 ≤ T.card) :
    (T.card : ℝ) * (2 / 3) ≤ ∑ b ∈ T, bfLoad I π b := by
  classical
  by_cases hl : last ∈ T
  · have he : (T.erase last).card + 1 = T.card := Finset.card_erase_add_one hl
    have he' : ((T.erase last).card : ℝ) + 1 = T.card := by exact_mod_cast he
    have h2 : (2 : ℝ) ≤ (T.erase last).card := by exact_mod_cast (show 2 ≤ (T.erase last).card by omega)
    have hs := d3_sum_const_le (T.erase last) (bfLoad I π) (q := 2 / 3 + x) (fun b hb =>
      hV b (hTV (Finset.mem_of_mem_erase hb)) (Finset.mem_erase.mp hb).1)
    have heq := Finset.sum_erase_add T (bfLoad I π) hl
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hx]
  · exact d3_sum_const_le T (bfLoad I π) (fun b hb => by
      have hv := hV b (hTV hb) (fun he => hl (he ▸ hb))
      linarith)

/-- The remaining-volume lower bound with a selected high-volume subfamily.
Choose exactly `k` unused regular/big bins and use pair separation on all
other actual bins. The selected family itself need not consist of ordinary
bins, provided it is contained in the cover so the capacity count is exact. -/
theorem d3_remaining_volume (V A : Finset (Fin (bins I π))) (last : Fin (bins I π)) {x : ℝ}
    (hx : 0 ≤ x) (hlast : bfLoad I π last = 2 / 3 - 2 * x)
    (hV : ∀ b ∈ V, b ≠ last → 2 / 3 + x ≤ bfLoad I π b)
    (hAV : A ⊆ V) {k : ℕ} (hk : 3 ≤ k) (hcount : A.card + k ≤ V.card)
    (hrest : A.card + k + 2 ≤ bins I π) :
    (∑ b ∈ A, bfLoad I π b) + (k : ℝ) * (2 / 3) +
      ((bins I π : ℝ) - (A.card : ℝ) - k) / 2 < volume I := by
  classical
  have hcnt := Finset.card_sdiff_add_card_eq_card hAV
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (show k ≤ (V \ A).card by omega)
  have hTV : T ⊆ V := fun b hb => (Finset.mem_sdiff.mp (hT hb)).1
  have hdis : Disjoint A T := Finset.disjoint_left.mpr (fun b hb ht => (Finset.mem_sdiff.mp (hT ht)).2 hb)
  let U := A ∪ T
  have hu : U.card = A.card + k := by rw [show U = _ by rfl, Finset.card_union_of_disjoint hdis, hc]
  have hr := d3_card_rest (π := π) U
  rw [hu] at hr
  have hr' : ((Finset.univ \ U).card : ℝ) + (A.card : ℝ) + (k : ℝ) = bins I π := by
    exact_mod_cast (show (Finset.univ \ U).card + A.card + k = bins I π by omega)
  have hR := sum_actual_load_gt_half_card I π (Finset.univ \ U) (by omega)
  change _ < ∑ b ∈ Finset.univ \ U, bfLoad I π b at hR
  have hS := d3_volume_rest (π := π) U
  rw [show U = _ by rfl, Finset.sum_union hdis] at hS
  have hTvol := d3_cover_subset_volume (π := π) V last hx hlast hV T hTV (by omega)
  rw [hc] at hTvol
  linarith

private theorem d3_slack_small (k B ρ : ℕ) (h8 : 8 ≤ k) (h9 : k ≤ 9)
    (hv : 17 * k < 10 * B) (hρ : k + (10 * B - 17 * k) < 2 * ρ) :
    7 ≤ ρ ∧ ((k : ℝ) ≤ (B : ℝ) / 2 + 7 / 6) ∧ 9 ≤ B := by
  have he : k = 8 ∨ k = 9 := by omega
  rcases he with rfl | rfl
  · have hB : 14 ≤ B := by omega
    have hBR : (14 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    exact ⟨by omega, by norm_num; linarith, by omega⟩
  · have hB : 16 ≤ B := by omega
    have hBR : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    exact ⟨by omega, by norm_num; linarith, by omega⟩

/-- Close the k=8,9 light-last candidates by volume rather than needing four
eligible successors. The exact slack form of Lemma 4.5(iv) supplies seven
regular bins, including when both singleton-freaky exclusions occur. -/
theorem d3_no_opt_eight_nine {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    (h8 : 8 ≤ opt I) (h9 : opt I ≤ 9) (hbad : 17 * opt I < 10 * bins I π)
    (hρ : opt I + (10 * bins I π - 17 * opt I) < 2 * (n + 1)) : False := by
  obtain ⟨h7, hbudget, hB⟩ := d3_slack_small _ _ _ h8 h9 hbad hρ
  let V := (Finset.univ : Finset (Fin (n + 1))).map C
  have hV : ∀ b ∈ V, (∃ i, C i = b) ∨ 5 / 6 ≤ bfLoad I π b := by
    intro b hb
    obtain ⟨i, _, he⟩ := Finset.mem_map.mp hb
    exact Or.inl ⟨i, he⟩
  have hvcard : V.card = n + 1 := by simp [V]
  have hv := d3_remaining_volume (π := π) V ∅ (C (Fin.last n)) hx hlight
    (fun _ hb hLast => d3_regular_big_high h V hV hhalf hlight hb hLast)
    (Finset.empty_subset V) (k := 7) (by decide) (by simpa using (hvcard ▸ h7)) (by simpa using hB)
  have hopt := volume_le_opt I
  simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero] at hv
  linarith

private theorem d3_med_slack (k B ρ : ℕ) (hk₁ : 10 ≤ k) (hk₂ : k ≤ 21)
    (hk14 : k ≠ 14) (hk17 : k ≠ 17) (hv : 17 * k < 10 * B)
    (hρ : k + (10 * B - 17 * k) < 2 * ρ) : 3 ≤ 10 * B - 17 * k ∧ 8 ≤ ρ := by
  have hk : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 15 ∨ k = 16 ∨
      k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Case 3.2 with `10 ≤ OPT ≤ 21`, excluding 14 and 17. This is the
weight-budget contradiction once the non-regular classes (including the
freaky payment when applicable) give their strict outside charge. -/
theorem d3_no_middle_opt_with_outside_charge {C : Fin (n + 1) ↪ Fin (bins I π)}
    {E : Finset (Fin I.n)} (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (d₀ f₁ : Option (Label I)) {x W : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    (hE : E.card ≤ 2) (hk₁ : 10 ≤ opt I) (hk₂ : opt I ≤ 21) (hk14 : opt I ≠ 14) (hk17 : opt I ≠ 17)
    (hv : 17 * opt I < 10 * bins I π)
    (hρ : opt I + (10 * bins I π - 17 * opt I) < 2 * (n + 1))
    (houtside : (bins I π : ℝ) - (n + 1 : ℝ) + d2RegularWeight (π := π) C E d₀ f₁ < W)
    (hW : W ≤ (17 / 10 : ℝ) * (opt I : ℝ)) : False := by
  obtain ⟨hslack, h8⟩ := d3_med_slack _ _ _ hk₁ hk₂ hk14 hk17 hv hρ
  have hc := (d2_alpha_count h mark hE).1
  have hα : 4 ≤ d2Alpha (π := π) C E mark := by omega
  have hw := (d2_actual_thresholds h mark d₀ f₁ hx hhalf hlight).1 hα
  have hslack' : (17 * opt I + 3 : ℕ) ≤ 10 * bins I π := by omega
  have hcast : (17 : ℝ) * (opt I : ℝ) + 3 ≤ 10 * (bins I π : ℝ) := by exact_mod_cast hslack'
  linarith

/-- The OPT=14/17 volume close. At fourteen, four rank-four bins and nine
regular/big bins suffice; so do three rank-four bins and ten regular/big
bins. At seventeen one uses five rank-four bins and eleven regular/big bins. -/
theorem d3_no_special_opt_of_ranks {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (V : Finset (Fin (bins I π))) (hCV : ∀ i, C i ∈ V)
    (hV : ∀ b ∈ V, (∃ i, C i = b) ∨ 5 / 6 ≤ bfLoad I π b)
    {x : ℝ} (hx : 0 ≤ x) (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    (hcase : (opt I = 14 ∧ 24 ≤ bins I π ∧
      ((4 ≤ (d2Rank4 (π := π) C E mark).card ∧ 9 ≤ V.card) ∨
        (3 ≤ (d2Rank4 (π := π) C E mark).card ∧ 10 ≤ V.card))) ∨
      (opt I = 17 ∧ 29 ≤ bins I π ∧ 5 ≤ (d2Rank4 (π := π) C E mark).card ∧ 11 ≤ V.card)) : False := by
  have aux {m k : ℕ} (hm₁ : 2 ≤ m) (hm₂ : m ≤ 5) (hk : 3 ≤ k)
      (hm : m ≤ (d2Rank4 (π := π) C E mark).card) (hcnt : m + k ≤ V.card)
      (hrest : m + k + 2 ≤ bins I π)
      (hbudget : (opt I : ℝ) ≤ ((m : ℝ) - 1) + (5 - (m : ℝ)) / 6 +
        (k : ℝ) * (2 / 3) + ((bins I π : ℝ) - (m : ℝ) - k) / 2) : False := by
    obtain ⟨A, hA, ha, hmass⟩ := d3_choose_rank_four h mark hm₁ hm₂ hm
    have hAV : A ⊆ V := by
      intro b hb; obtain ⟨i, _, rfl⟩ := ha b hb; exact hCV i.succ
    have hv := d3_remaining_volume (π := π) V A (C (Fin.last n)) hx hlight
      (fun _ hb hLast => d3_regular_big_high h V hV hhalf hlight hb hLast)
      hAV hk (by rwa [hA]) (by rwa [hA])
    rw [hA] at hv
    linarith [volume_le_opt I]
  rcases hcase with ⟨hk, hB, hsmall | hsmall⟩ | ⟨hk, hB, hF, hV'⟩
  · have hb : (24 : ℝ) ≤ (bins I π : ℝ) := by exact_mod_cast hB
    exact aux (m := 4) (k := 5) (by decide) (by decide) (by decide)
      hsmall.1 hsmall.2 (by omega) (by rw [hk]; norm_num; linarith)
  · have hb : (24 : ℝ) ≤ (bins I π : ℝ) := by exact_mod_cast hB
    exact aux (m := 3) (k := 7) (by decide) (by decide) (by decide)
      hsmall.1 hsmall.2 (by omega) (by rw [hk]; norm_num; linarith)
  · have hb : (29 : ℝ) ≤ (bins I π : ℝ) := by exact_mod_cast hB
    exact aux (m := 5) (k := 6) (by decide) (by decide) (by decide)
      hF hV' (by omega) (by rw [hk]; norm_num; linarith)

/-- Exact residual rank restrictions before the special-OPT volume close.
The weakest fourteen-bin branch has exactly 24 BF bins, nine regular bins,
and two eligible rank-two/three edges plus three rank-four edges. -/
theorem d3_special_rank_requirements {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (hE : E.card ≤ 2) (hv : 17 * opt I < 10 * bins I π)
    (hρ : opt I + (10 * bins I π - 17 * opt I) < 2 * (n + 1))
    (hα : d2Alpha (π := π) C E mark < 8) :
    let q := (d2Rank23 (π := π) C E mark).card
    let r := (d2Rank4 (π := π) C E mark).card
    (opt I = 14 → 24 ≤ bins I π ∧ 9 ≤ n + 1 ∧ 3 ≤ r ∧
      (r = 3 → bins I π = 24 ∧ n + 1 = 9 ∧ q = 2)) ∧
    (opt I = 17 → 29 ≤ bins I π ∧ 10 ≤ n + 1 ∧ 5 ≤ r) := by
  have hc := d2_eligible_count h mark hE
  unfold d2Alpha at hα
  dsimp only
  constructor <;> intro hk <;> rw [hk] at hv hρ <;> omega

/-- Close the tight fourteen-bin freaky residual (24 BF, nine regular and
at least three eligible rank-four successors). The freaky pair supplies
its actual 4.3(i) size gain; the small singleton supplies the complementary
4.4(ii) gain. Since `g₀` is reserved, `G` is outside the selected rank-four
family and is never charged twice. -/
theorem d3_no_fourteen_freaky_tight {C : Fin (n + 1) ↪ Fin (bins I π)}
    {g₀ d₀ : Fin I.n} (h : D2Trace I π C {g₀}) (g : Fin (n + 1))
    (F D : Fin (bins I π)) (hF : ∀ i, F ≠ C i) (hD : ∀ i, D ≠ C i) (hDF : D ≠ F)
    (hsg : finalDest I π g₀ = C g) (hd₀ : SmallSingleton I π D d₀)
    (hGF : 1 + I.size (π d₀) < bfLoad I π (C g) + bfLoad I π F)
    (hopt : opt I = 14) (hB : bins I π = 24) (hρ : n + 1 = 9)
    (hr : 3 ≤ (d2Rank4 (π := π) C {g₀} (some (g, g₀))).card)
    {x : ℝ} (hx : 0 ≤ x) (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x) : False := by
  classical
  let mark : Option (Fin (n + 1) × Fin I.n) := some (g, g₀)
  obtain ⟨A, hA, ha, hAvol⟩ := d3_choose_rank_four h mark (m := 3) (by decide) (by decide) hr
  let R := (Finset.univ : Finset (Fin (n + 1))).map C
  have hR : R.card = 9 := by simp [R, hρ]
  have hAR : A ⊆ R := by
    intro a haa; obtain ⟨i, _, rfl⟩ := ha a haa; exact Finset.mem_map.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
  have hgR : C g ∈ R := Finset.mem_map.mpr ⟨g, Finset.mem_univ _, rfl⟩
  have hgA : C g ∉ A := by
    intro hmem
    obtain ⟨i, hi, hei⟩ := ha (C g) hmem
    have hel : d2Eligible (π := π) C {g₀} mark i := (Finset.mem_filter.mp hi).2.1
    have hex : g₀ ∈ receipts I π (C i.succ).val I.n :=
      mem_receipts.mpr ⟨g₀.isLt, (congrArg Fin.val (hsg.trans hei.symm)).symm⟩
    exact Finset.disjoint_left.mp hel.2.1 hex (Finset.mem_singleton_self _)
  let T := R \ insert (C g) A
  have hsub : insert (C g) A ⊆ R := Finset.insert_subset_iff.mpr ⟨hgR, hAR⟩
  have hT : T.card = 5 := by
    have ht := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hgA, hA, hR] at ht
    change T.card + (3 + 1) = 9 at ht
    omega
  have hcover (b) (hb : b ∈ R) : (∃ i, C i = b) ∨ 5 / 6 ≤ bfLoad I π b := by
    obtain ⟨i, _, he⟩ := Finset.mem_map.mp hb; exact Or.inl ⟨i, he⟩
  have hTv := d3_cover_subset_volume (π := π) R (C (Fin.last n)) hx hlight
    (fun _ hb hh => d3_regular_big_high h R hcover hhalf hlight hb hh) T
    (fun _ hb => (Finset.mem_sdiff.mp hb).1) (by omega)
  rw [hT] at hTv
  have hsum := Finset.sum_sdiff hsub (f := bfLoad I π)
  rw [Finset.sum_insert hgA] at hsum
  let U := insert F R
  have hFR : F ∉ R := by
    intro hh; obtain ⟨i, _, he⟩ := Finset.mem_map.mp hh; exact hF i he.symm
  have hU : U.card = 10 := by rw [show U = _ by rfl, Finset.card_insert_of_notMem hFR, hR]
  have hDR : D ∉ R := by
    intro hh; obtain ⟨i, _, he⟩ := Finset.mem_map.mp hh; exact hD i he.symm
  have hDrest : D ∈ Finset.univ \ U :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [U, hDF, hDR]⟩
  have hrCard := d3_card_rest (π := π) U
  have hrc : (Finset.univ \ U).card = 14 := by omega
  have hp := bfLoad_sum_of_d0 I π (Finset.univ \ U) D d₀ hd₀ hDrest
  rw [hrc] at hp
  have ht := d3_volume_rest (π := π) U
  rw [show U = _ by rfl, Finset.sum_insert hFR] at ht
  have ho : volume I ≤ 14 := by simpa [hopt] using volume_le_opt I
  have hds := hd₀.2
  change (∑ b ∈ T, bfLoad I π b) + (bfLoad I π (C g) + ∑ a ∈ A, bfLoad I π a) = _ at hsum
  have hp' : 7 + 12 * (1 / 2 - I.size (π d₀)) ≤ ∑ b ∈ Finset.univ \ U, bfLoad I π b := by
    convert hp using 1 <;> norm_num
  linarith only [hAvol, hp', hTv, hsum, ht, ho, hds, hGF]

end BFAbsolute.DosaSgall
