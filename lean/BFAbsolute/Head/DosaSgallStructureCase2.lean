import BFAbsolute.Head.DosaSgallStructureD2

/-! Appendix D, Case 2: one actual light nonterminal regular bin. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} {n : ℕ}

private theorem case2_pair_size {b : Fin (bins I π)} {c d : Fin I.n}
    (hc : c ∈ d1Medium I π b) (hd : d ∈ d1Medium I π b) (hcd : c ≠ d) :
    I.size (π c) + I.size (π d) ≤ bfLoad I π b := by
  have hs : ({c, d} : Finset (Fin I.n)) ⊆ receipts I π b.val I.n := by
    simp [Finset.insert_subset_iff, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hd).1]
  have hm := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hs
    (fun j _ _ => (I.size_pos (π j)).le)
  rw [Finset.sum_pair hcd, ← load_eq_sum_receipts I π _ _ le_rfl] at hm
  exact hm

/-- Every regular bin after the light bin has exactly two non-small
receipts, each bigger than `1/3+x`, and its load exceeds `2/3+2x`. Small
receipts need not be ruled out or used for charging. -/
theorem case2_later_geometry {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k : Fin n) {i : Fin (n + 1)} (hi : k.castSucc < i)
    {x : ℝ} (hx : 0 < x) (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    2 / 3 + 2 * x < bfLoad I π (C i) ∧
      (d1Medium I π (C i)).card = 2 ∧
      ∀ j ∈ d1Medium I π (C i), 1 / 3 + x < I.size (π j) := by
  classical
  obtain ⟨c, d, he⟩ := h.ordered_edges k.castSucc i hi
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall he
  have hcd : c ≠ d := by intro eq; have ha := he.pair.adjacent; rw [eq] at ha; omega
  have hs (j) (hj : j ∈ d1Medium I π (C i)) : 1 / 3 + x < I.size (π j) := by
    have hr := (d1_medium_refusal he hj).2
    rw [hlight] at hr
    linarith
  have hsubset : ({c, d} : Finset (Fin I.n)) ⊆ d1Medium I π (C i) := by
    simp [Finset.insert_subset_iff, hc, hd]
  have heq : d1Medium I π (C i) = {c, d} := by
    apply Finset.Subset.antisymm _ hsubset
    intro j hj
    by_contra hn
    have hjc : j ≠ c := fun eq => hn (by simp [eq])
    have hjd : j ≠ d := fun eq => hn (by simp [eq])
    have hsub : ({j, c, d} : Finset (Fin I.n)) ⊆ receipts I π (C i).val I.n := by
      simp [Finset.insert_subset_iff, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hc).1,
        (Finset.mem_filter.mp hd).1]
    have hm := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => I.size (π j)) hsub
      (fun j _ _ => (I.size_pos (π j)).le)
    rw [Finset.sum_insert (by simp [hjc, hjd] : j ∉ ({c, d} : Finset (Fin I.n))), Finset.sum_pair hcd,
      ← load_eq_sum_receipts I π _ _ le_rfl] at hm
    change _ ≤ bfLoad I π (C i) at hm
    linarith [hs c hc, hs d hd, (Finset.mem_filter.mp hj).2, he.right_common]
  refine ⟨?_, by rw [heq, Finset.card_pair hcd], hs⟩
  linarith [case2_pair_size hc hd hcd, hs c hc, hs d hd]

/-- No later regular bin reserves either of its two non-small receipts.
This is a consequence of the rank bound and exceptional admissibility,
not a separate assumption that all such receipt sets avoid `E`. -/
theorem case2_later_non_small_disjoint {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k i : Fin n) (hi : k.castSucc < i.succ)
    {x : ℝ} (hx : 0 < x) (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    Disjoint (d1Medium I π (C i.succ)) E := by
  classical
  let R := d1Medium I π (C i.succ)
  have hR : R.card = 2 := (case2_later_geometry h k hi hx hlight).2.1
  obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
  have hs : ({u, v} : Finset (Fin I.n)) ⊆ R \ E :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair huv] at hc
  have he : R \ E = R := Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)
  apply Finset.disjoint_left.mpr
  intro j hj hE
  have hh : j ∈ R \ E := he.symm ▸ hj
  exact (Finset.mem_sdiff.mp hh).2 hE

private theorem case2_other_sizes {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k : Fin n) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) {i : Fin (n + 1)} (hi : i ≠ k.castSucc) :
    2 / 3 ≤ bfLoad I π (C i) := by
  rcases lt_or_gt_of_ne hi with hbefore | hafter
  · obtain ⟨c, d, he⟩ := h.ordered_edges i k.castSucc hbefore
    have hh := d1_prior_load_from_light he (x := x / 2) (by linarith)
    linarith
  · have hh := (case2_later_geometry h k hafter hx hlight).1
    linarith

private theorem case2_bonusFloor_large {z : ℝ} (hz : 1 / 3 ≤ z) : bonusFloor z = 1 / 10 := by
  unfold bonusFloor
  rw [min_eq_left (by linarith : (1 / 10 : ℝ) ≤ (3 / 5) * (z - 1 / 6)), max_eq_right (by norm_num)]

private theorem case2_paid_receipt {b : Fin (bins I π)} {E : Finset (Fin I.n)} {j : Fin I.n}
    (hj : j ∈ d1Medium I π b \ E) : j ∈ receipts I π b.val I.n \ E :=
  Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩

/-- Definition 4.9(i) retains two distinct actual receipts in every later
bin. Both earn at least a tenth by the geometry; a reserved small receipt
is irrelevant. -/
theorem case2_later_paid_bonus {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k i : Fin n) (hi : k.castSucc < i.succ)
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    1 / 5 ≤ retainedBonus I π d₀ f₁ E (C i.succ) := by
  classical
  obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
  have hs := (case2_later_geometry h k hi hx hlight).2.2
  have hb (j) (hj : j ∈ d1Medium I π (C i.succ) \ E) : 1 / 10 ≤ modifiedBonus I.size d₀ f₁ (π j) := by
    have hbonus := bonusFloor_le_modifiedBonus I.size d₀ f₁ (π j) (I.size_pos (π j)).le
    have hj' := hs j (Finset.mem_sdiff.mp hj).1
    rwa [case2_bonusFloor_large (by linarith : (1 / 3 : ℝ) ≤ I.size (π j))] at hbonus
  have hsub : ({u, v} : Finset (Fin I.n)) ⊆ receipts I π (C i.succ).val I.n \ E :=
    Finset.insert_subset_iff.mpr ⟨case2_paid_receipt hu, Finset.singleton_subset_iff.mpr (case2_paid_receipt hv)⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => modifiedBonus I.size d₀ f₁ (π j)) hsub
    (fun j _ _ => (bonusFloor_nonneg _).trans (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le))
  rw [Finset.sum_pair huv] at hsum
  change _ ≤ retainedBonus I π d₀ f₁ E (C i.succ) at hsum
  linarith [hb u hu, hb v hv]

private theorem case2_edge_pay {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k i : Fin n) (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    1 ≤ d2EdgeCharge (π := π) C E d₀ f₁ i + (if i = k then (6 / 5) * x else 0) := by
  classical
  have his : i.castSucc < i.succ := by change i.val < i.val + 1; omega
  by_cases hik : i = k
  · subst i
    have hb := case2_later_paid_bonus h k k his d₀ f₁ hx hlight
    simp only [d2EdgeCharge, hlight, if_true]
    linarith
  · have hic : i.castSucc ≠ k.castSucc := fun e => hik (Fin.ext (congrArg (fun j : Fin (n + 1) => j.val) e))
    have hl := case2_other_sizes h k hx hlight hic
    obtain ⟨c, d, he⟩ := h.ordered_edges i.castSucc i.succ his
    obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
    have htwo : ChargingEdge I π E (C i.castSucc) (C i.succ) :=
      ⟨u, v, huv, case2_paid_receipt hu, case2_paid_receipt hv,
        (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
        (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩
    simpa only [if_neg hik, add_zero, d2EdgeCharge] using
      charge_successor I π d₀ f₁ E (C i.castSucc) (C i.succ) hl htwo

/-- Stronger edge-subset form. Only the outgoing light edge may have a
shortfall. The strictly higher terminal scaled size pays for it even when
an arbitrary edge is omitted. -/
theorem case2_subsum {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k : Fin n) (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) (S : Finset (Fin n)) :
    (S.card : ℝ) + 4 / 5 + (6 / 5) * x < (6 / 5) * bfLoad I π (C (Fin.last n)) +
      ∑ i ∈ S, d2EdgeCharge (π := π) C E d₀ f₁ i := by
  classical
  have hkl : k.castSucc < Fin.last n := k.isLt
  have hl := (case2_later_geometry h k hkl hx hlight).1
  have hsum := Finset.sum_le_sum (s := S) (fun i _ => case2_edge_pay h k i d₀ f₁ hx hlight)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib] at hsum
  have he : (∑ i ∈ S, if i = k then (6 / 5 : ℝ) * x else 0) ≤ (6 / 5) * x := by
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk, mul_nonneg (by norm_num : 0 ≤ (6 / 5 : ℝ)) hx.le]
  linarith

private theorem case2_first_bonus (C : Fin (n + 1) ↪ Fin (bins I π))
    (E : Finset (Fin I.n)) (d₀ f₁ : Option (Label I)) : 0 ≤ retainedBonus I π d₀ f₁ E (C 0) :=
  Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)

/-- Proposition 4.11(i) in Case 2, with an explicit strictly positive
margin from the light nonterminal offset. -/
theorem case2_regular_weight {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k : Fin n) (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    (n + 1 : ℝ) - 1 / 5 + (6 / 5) * x < d2RegularWeight (π := π) C E d₀ f₁ := by
  have hs := case2_subsum h k d₀ f₁ hx hlight Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  rw [d2_regular_weight_eq]
  linarith [case2_first_bonus (π := π) C E d₀ f₁]

/-- Omit one actual edge at its exact scaled-predecessor/retained-successor
charge. Unlike a bound using an upper bound on the omitted charge, this
also handles omission of the light outgoing edge with no bonus equality. -/
theorem case2_omit_edge {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (k g : Fin n) (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    (n + 1 : ℝ) - 6 / 5 + (6 / 5) * x <
      d2RegularWeight (π := π) C E d₀ f₁ - d2EdgeCharge (π := π) C E d₀ f₁ g := by
  classical
  let S : Finset (Fin n) := Finset.univ.erase g
  have hS : S.card + 1 = n := by simpa [S] using Finset.card_erase_add_one (Finset.mem_univ g)
  have hS' : (S.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hS
  have hs := case2_subsum h k d₀ f₁ hx hlight S
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (d2EdgeCharge (π := π) C E d₀ f₁) (Finset.mem_univ g)
  change (∑ i ∈ S, d2EdgeCharge (π := π) C E d₀ f₁ i) + d2EdgeCharge (π := π) C E d₀ f₁ g = _ at he
  rw [d2_regular_weight_eq]
  linarith [case2_first_bonus (π := π) C E d₀ f₁]

/-- Proposition 4.11(iii) in the actual singleton freaky splice. Subtract
exactly the reserved bonus, the scaled load of `G`, and the full successor
bonus; the singleton reservation is in `G`, so the last bonus is unmodified. -/
theorem case2_freaky_splice {C : Fin (n + 1) ↪ Fin (bins I π)} {g₀ : Fin I.n}
    (h : D2Trace I π C {g₀}) (k g : Fin n) (hg : finalDest I π g₀ = C g.castSucc)
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 < x)
    (hlight : bfLoad I π (C k.castSucc) = 2 / 3 - x) :
    (n + 1 : ℝ) - 6 / 5 + (6 / 5) * x <
      (∑ i : Fin (n + 1), bfWeight I π d₀ f₁ (C i)) - modifiedBonus I.size d₀ f₁ (π g₀) -
        (6 / 5) * bfLoad I π (C g.castSucc) - retainedBonus I π d₀ f₁ ∅ (C g.succ) := by
  classical
  have hre := case2_omit_edge h k g d₀ f₁ hx hlight
  have hG : g₀ ∉ receipts I π (C g.succ).val I.n := by
    intro he
    have he' : finalDest I π g₀ = C g.succ := Fin.ext (mem_receipts.mp he).2.symm
    have he'' := C.injective (hg.symm.trans he')
    have hz := congrArg (fun i : Fin (n + 1) => i.val) he''
    change g.val = g.val + 1 at hz
    omega
  have hdiff : receipts I π (C g.succ).val I.n \ {g₀} = receipts I π (C g.succ).val I.n := by
    ext i
    by_cases e : i = g₀
    · subst i; simp [hG]
    · simp [e]
  have hbonus : retainedBonus I π d₀ f₁ {g₀} (C g.succ) = retainedBonus I π d₀ f₁ ∅ (C g.succ) := by
    simp only [retainedBonus, hdiff, Finset.sdiff_empty]
  have hE : ∀ j ∈ ({g₀} : Finset (Fin I.n)), ∃ i, finalDest I π j = C i := by
    intro j hj
    exact ⟨g.castSucc, (Finset.mem_singleton.mp hj).symm ▸ hg⟩
  rw [d2_weight_eq_sub_reserved (π := π) C {g₀} d₀ f₁ hE, Finset.sum_singleton, d2EdgeCharge, hbonus] at hre
  linarith

end BFAbsolute.DosaSgall
