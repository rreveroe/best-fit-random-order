import BFAbsolute.Head.DosaSgallStructureD1

/-! Actual regular-chain edge accounting for Appendix D, Lemma D.2. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} {n : ℕ}

/-- `C` lists the `n+1` distinct regular bins in opening order. Every ordered
pair satisfies the actual normalized edge hypotheses. The final conjunct is
Definition 4.9(i), before deducing refusal from regularity. -/
structure D2Trace (I : Instance) (π : Order I) {n : ℕ}
    (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n)) : Prop where
  ordered_edges : ∀ i j : Fin (n + 1), i < j → ∃ c d, D1Edge I π (C i) (C j) c d
  paid_two : ∀ i : Fin n, ∃ u v, u ≠ v ∧
    u ∈ d1Medium I π (C i.succ) \ E ∧ v ∈ d1Medium I π (C i.succ) \ E

/-- In the freaky case the mark consists of the index of `G` and the position
of `g₀`. The regular case is `none`. Only when `E = {g₀}` is the outgoing
edge of `G` treated specially, including when its successor is terminal. -/
def d2FreakyGap (E : Finset (Fin I.n)) (mark : Option (Fin (n + 1) × Fin I.n)) (i : Fin n) : Prop :=
  ∃ g₀, mark = some (i.castSucc, g₀) ∧ E = {g₀}

/-- The exact D.2 non-exceptional successors: not terminal, containing no
exceptional receipt (small or otherwise), and not the singleton freaky splice. -/
def d2Eligible (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (mark : Option (Fin (n + 1) × Fin I.n)) (i : Fin n) : Prop :=
  i.succ ≠ Fin.last n ∧ Disjoint (receipts I π (C i.succ).val I.n) E ∧ ¬ d2FreakyGap E mark i

noncomputable def d2Rank23 (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (mark : Option (Fin (n + 1) × Fin I.n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => d2Eligible (π := π) C E mark i ∧
    ((d1Medium I π (C i.succ)).card = 2 ∨ (d1Medium I π (C i.succ)).card = 3)

noncomputable def d2Rank4 (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (mark : Option (Fin (n + 1) × Fin I.n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => d2Eligible (π := π) C E mark i ∧ (d1Medium I π (C i.succ)).card = 4

noncomputable def d2Alpha (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (mark : Option (Fin (n + 1) × Fin I.n)) : ℕ :=
  2 * (d2Rank23 (π := π) C E mark).card + (d2Rank4 (π := π) C E mark).card

/-- The actual edge pays only the scaled predecessor and the retained bonus
of its successor; the other two terms must survive the freaky subtraction. -/
noncomputable def d2EdgeCharge (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (d₀ f₁ : Option (Label I)) (i : Fin n) : ℝ :=
  (6 / 5) * bfLoad I π (C i.castSucc) + retainedBonus I π d₀ f₁ E (C i.succ)

/-- Exactly the regular chain's scaled loads plus non-reserved bonuses. -/
noncomputable def d2RegularWeight (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (d₀ f₁ : Option (Label I)) : ℝ :=
  ∑ i : Fin (n + 1), ((6 / 5) * bfLoad I π (C i) + retainedBonus I π d₀ f₁ E (C i))

private theorem d2_lt_edge (i : Fin n) : i.castSucc < i.succ := by
  change i.val < i.val + 1
  omega

private theorem d2_before_last {i : Fin (n + 1)} (hi : i ≠ Fin.last n) : i < Fin.last n := by
  change i.val < n
  have hn : i.val ≠ n := fun h => hi (Fin.ext h)
  have hlt := i.isLt
  omega

private theorem d2_castSucc_ne_last (i : Fin n) : i.castSucc ≠ Fin.last n := fun he => by
  have h := congrArg Fin.val he
  change i.val = n at h
  exact i.isLt.ne h

private theorem d2_medium_paid {b : Fin (bins I π)} {E : Finset (Fin I.n)} {j : Fin I.n}
    (h : j ∈ d1Medium I π b \ E) : j ∈ receipts I π b.val I.n \ E :=
  Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1, (Finset.mem_sdiff.mp h).2⟩

private theorem d2_edge_pay {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x) (i : Fin n) :
    1 + (if i ∈ d2Rank23 (π := π) C E mark then (3 / 5 : ℝ) * x else 0) +
      (if i ∈ d2Rank4 (π := π) C E mark then (3 / 10 : ℝ) * x else 0) ≤
      d2EdgeCharge (π := π) C E d₀ f₁ i := by
  classical
  obtain ⟨c, d, he⟩ := h.ordered_edges i.castSucc i.succ (d2_lt_edge i)
  obtain ⟨cl, dl, hlast⟩ := h.ordered_edges i.castSucc (Fin.last n)
    (d2_before_last (d2_castSucc_ne_last i))
  have hleft := d1_prior_load_from_light hlast hlight
  have hbase : 1 ≤ d2EdgeCharge (π := π) C E d₀ f₁ i := by
    obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
    have htwo : ChargingEdge I π E (C i.castSucc) (C i.succ) :=
      ⟨u, v, huv, d2_medium_paid hu, d2_medium_paid hv,
        (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
        (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩
    exact charge_successor I π d₀ f₁ E (C i.castSucc) (C i.succ) (by linarith) htwo
  by_cases he' : d2Eligible (π := π) C E mark i
  · obtain ⟨cr, dr, hright⟩ := h.ordered_edges i.succ (Fin.last n) (d2_before_last he'.1)
    have hpaid : Disjoint (d1Medium I π (C i.succ)) E :=
      Finset.disjoint_left.mpr fun _ hj => Finset.disjoint_left.mp he'.2.1 (Finset.mem_filter.mp hj).1
    have hD1 := d1_actual_charge he d₀ f₁ hx (by linarith)
      hleft.le (d1_prior_load_from_light hright hlight).le hpaid
    rcases d1_rank_cases he with hr | hr | hr
    · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD1.1 (Or.inl hr)
    · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD1.1 (Or.inr hr)
    · simpa [d2Rank23, d2Rank4, he', hr, d2EdgeCharge] using hD1.2 hr
  · simpa [d2Rank23, d2Rank4, he'] using hbase

private theorem d2_first_bonus_nonneg (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (d₀ f₁ : Option (Label I)) : 0 ≤ retainedBonus I π d₀ f₁ E (C 0) :=
  Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
    (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)

/-- Exact accounting identity for all edges, including the first bonus and
terminal scaled load. No exceptional bonus is counted in two edge charges. -/
theorem d2_regular_weight_eq (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (d₀ f₁ : Option (Label I)) :
    d2RegularWeight (π := π) C E d₀ f₁ =
      (6 / 5) * bfLoad I π (C (Fin.last n)) +
        (∑ i : Fin n, d2EdgeCharge (π := π) C E d₀ f₁ i) + retainedBonus I π d₀ f₁ E (C 0) := by
  unfold d2RegularWeight d2EdgeCharge
  simp only [Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (6 / 5 : ℝ) * bfLoad I π (C i)),
    Fin.sum_univ_succ (fun i : Fin (n + 1) => retainedBonus I π d₀ f₁ E (C i))]
  ring

private theorem d2_subsum {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    (S : Finset (Fin n)) (h23 : d2Rank23 (π := π) C E mark ⊆ S) (h4 : d2Rank4 (π := π) C E mark ⊆ S) :
    ((S.card : ℝ) + 1) - 1 / 5 + ((3 / 10 : ℝ) * (d2Alpha (π := π) C E mark : ℝ) - 12 / 5) * x ≤
      (6 / 5) * bfLoad I π (C (Fin.last n)) + ∑ i ∈ S, d2EdgeCharge (π := π) C E d₀ f₁ i := by
  have hl : 4 / 5 - (12 / 5) * x ≤ (6 / 5) * bfLoad I π (C (Fin.last n)) := by linarith
  have hsum := light_last_weight_sum S _ _ h23 h4 x _ (d2EdgeCharge (π := π) C E d₀ f₁) hl
    (fun i _ => d2_edge_pay h mark d₀ f₁ hx hhalf hlight i)
  simpa [d2Alpha, Nat.cast_add, Nat.cast_mul] using hsum

/-- The full D.2 deficit formula on an actual light-terminal chain, for the
precisely filtered rank sets. It is retained even when alpha is below eight. -/
theorem d2_actual_bound {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x) :
    (n + 1 : ℝ) - 1 / 5 + ((3 / 10 : ℝ) * (d2Alpha (π := π) C E mark : ℝ) - 12 / 5) * x ≤
      d2RegularWeight (π := π) C E d₀ f₁ := by
  have hs := d2_subsum h mark d₀ f₁ hx hhalf hlight Finset.univ
    (Finset.subset_univ _) (Finset.subset_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  rw [d2_regular_weight_eq]
  exact hs.trans (le_add_of_nonneg_right (d2_first_bonus_nonneg (π := π) C E d₀ f₁))

/-- D.2(i) and (ii) at their exact thresholds. The alpha-four bound does not
assert the stronger alpha-eight bound in the range four through seven. -/
theorem d2_actual_thresholds {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n))
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x) :
    (4 ≤ d2Alpha (π := π) C E mark → (n + 1 : ℝ) - 3 / 10 ≤ d2RegularWeight (π := π) C E d₀ f₁) ∧
    (8 ≤ d2Alpha (π := π) C E mark → (n + 1 : ℝ) - 1 / 5 ≤ d2RegularWeight (π := π) C E d₀ f₁) := by
  have ht := light_last_thresholds _ _ _ _ hx (by linarith) (d2_actual_bound h mark d₀ f₁ hx hhalf hlight)
  exact ⟨fun h4 => ht.1 (by exact_mod_cast h4), fun h8 => ht.2 (by exact_mod_cast h8)⟩

/-- D.2(ii) for Proposition 4.11(iii). Removing the singleton freaky gap
costs exactly its edge charge, not either of the two full bin weights. -/
theorem d2_freaky_splice {C : Fin (n + 1) ↪ Fin (bins I π)} {g₀ : Fin I.n}
    (h : D2Trace I π C {g₀}) (g : Fin n)
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x)
    (hhalf : 1 / 2 ≤ bfLoad I π (C (Fin.last n)))
    (hlight : bfLoad I π (C (Fin.last n)) = 2 / 3 - 2 * x)
    (hα : 8 ≤ d2Alpha (π := π) C {g₀} (some (g.castSucc, g₀))) :
    (n + 1 : ℝ) - 6 / 5 ≤
      d2RegularWeight (π := π) C {g₀} d₀ f₁ - d2EdgeCharge (π := π) C {g₀} d₀ f₁ g := by
  classical
  let mark : Option (Fin (n + 1) × Fin I.n) := some (g.castSucc, g₀)
  let S : Finset (Fin n) := Finset.univ.erase g
  have hg : ¬ d2Eligible (π := π) C {g₀} mark g := fun hh => hh.2.2 ⟨g₀, rfl, rfl⟩
  have h23 : d2Rank23 (π := π) C {g₀} mark ⊆ S := by
    intro i hi
    have he : d2Eligible (π := π) C {g₀} mark i := (Finset.mem_filter.mp hi).2.1
    exact Finset.mem_erase.mpr ⟨fun hh => hg (hh ▸ he), Finset.mem_univ _⟩
  have h4 : d2Rank4 (π := π) C {g₀} mark ⊆ S := by
    intro i hi
    have he : d2Eligible (π := π) C {g₀} mark i := (Finset.mem_filter.mp hi).2.1
    exact Finset.mem_erase.mpr ⟨fun hh => hg (hh ▸ he), Finset.mem_univ _⟩
  have hb := d2_subsum h mark d₀ f₁ hx hhalf hlight S h23 h4
  have hc : S.card + 1 = n := by simpa [S] using Finset.card_erase_add_one (Finset.mem_univ g)
  have hc' : ((S.card : ℝ) + 1) = n := by exact_mod_cast hc
  rw [hc'] at hb
  have ha : (8 : ℝ) ≤ (d2Alpha (π := π) C {g₀} mark : ℝ) := by exact_mod_cast hα
  have hgain : 0 ≤ ((3 / 10 : ℝ) * (d2Alpha (π := π) C {g₀} mark : ℝ) - 12 / 5) * x :=
    mul_nonneg (by linarith) hx
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (d2EdgeCharge (π := π) C {g₀} d₀ f₁) (Finset.mem_univ g)
  change (∑ i ∈ S, d2EdgeCharge (π := π) C {g₀} d₀ f₁ i) + d2EdgeCharge (π := π) C {g₀} d₀ f₁ g = _ at he
  rw [d2_regular_weight_eq]
  linarith [d2_first_bonus_nonneg (π := π) C {g₀} d₀ f₁]

/-- With at most two reserved positions, at most three adjacent edges are
ineligible: the terminal edge plus at most two reservation-related edges.
The extra freaky edge can occur only for a singleton reservation, so it does
not become a fourth exclusion. This yields `rho - 4` eligible successors. -/
theorem d2_eligible_count {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n)) (hE : E.card ≤ 2) :
    n ≤ (d2Rank23 (π := π) C E mark).card + (d2Rank4 (π := π) C E mark).card + 3 := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun i => i.succ = Fin.last n
  let H : Finset (Fin n) := Finset.univ.filter fun i => ¬ Disjoint (receipts I π (C i.succ).val I.n) E
  let G : Finset (Fin n) := Finset.univ.filter fun i => d2FreakyGap E mark i
  have hJ : J.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have he := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    have he' := congrArg Fin.val he
    exact Fin.ext (by change i.val + 1 = j.val + 1 at he'; omega)
  have hG : G.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv, _⟩ := (Finset.mem_filter.mp hj).2
    have he := congrArg Prod.fst (Option.some.inj (hu.symm.trans hv))
    exact Fin.ext (congrArg (fun k : Fin (n + 1) => k.val) he)
  have hchoose (i : Fin n) (hi : i ∈ H) : ∃ j, j ∈ receipts I π (C i.succ).val I.n ∧ j ∈ E :=
    Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
  let f (i : Fin n) : Fin I.n := if hi : i ∈ H then Classical.choose (hchoose i hi) else ⟨0, I.n_pos⟩
  have hf (i : Fin n) (hi : i ∈ H) : f i ∈ receipts I π (C i.succ).val I.n ∧ f i ∈ E := by
    rw [show f i = Classical.choose (hchoose i hi) by simp [f, hi]]
    exact Classical.choose_spec (hchoose i hi)
  have hH : H.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).2)
    intro i hi j hj he
    have hd₁ := (mem_receipts.mp (hf i hi).1).2
    have hd₂ := (mem_receipts.mp (hf j hj).1).2
    rw [he] at hd₁
    have hsucc := C.injective (Fin.ext (hd₁.trans hd₂.symm))
    have he' := congrArg Fin.val hsucc
    exact Fin.ext (by change i.val + 1 = j.val + 1 at he'; omega)
  have hHG : H.card + G.card ≤ 2 := by
    by_cases hg : G.Nonempty
    · obtain ⟨i, hi⟩ := hg
      obtain ⟨j, _, hE'⟩ := (Finset.mem_filter.mp hi).2
      rw [hE', Finset.card_singleton] at hH
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hg, Finset.card_empty]
      omega
  let X := J ∪ (H ∪ G)
  have hX : X.card ≤ 3 := by
    have h₁ := Finset.card_union_le J (H ∪ G)
    have h₂ := Finset.card_union_le H G
    change (J ∪ (H ∪ G)).card ≤ 3
    omega
  let A := d2Rank23 (π := π) C E mark
  let B := d2Rank4 (π := π) C E mark
  have hXB : Xᶜ = A ∪ B := by
    ext i
    have hX' : i ∈ Xᶜ ↔ d2Eligible (π := π) C E mark i := by
      simp only [X, J, H, G, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, d2Eligible]
      tauto
    rw [hX', Finset.mem_union]
    have hr : (d1Medium I π (C i.succ)).card = 2 ∨ (d1Medium I π (C i.succ)).card = 3 ∨
        (d1Medium I π (C i.succ)).card = 4 := by
      obtain ⟨c, d, he⟩ := h.ordered_edges i.castSucc i.succ (d2_lt_edge i)
      exact d1_rank_cases he
    simp only [A, B, d2Rank23, d2Rank4, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have he := Finset.card_add_card_compl X
  rw [hXB, Fintype.card_fin] at he
  have hU := Finset.card_union_le A B
  change n ≤ A.card + B.card + 3
  omega

/-- Consequences of the exact count: a chain with at least twelve regular bins
already has alpha at least eight; if alpha is below eight, it has at most
eleven. The paper's remaining small-optimum case split is not assumed. -/
theorem d2_alpha_count {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)}
    (h : D2Trace I π C E) (mark : Option (Fin (n + 1) × Fin I.n)) (hE : E.card ≤ 2) :
    n + 1 ≤ d2Alpha (π := π) C E mark + 4 ∧
      (12 ≤ n + 1 → 8 ≤ d2Alpha (π := π) C E mark) ∧
      (d2Alpha (π := π) C E mark < 8 → n + 1 ≤ 11) := by
  have hc := d2_eligible_count h mark hE
  unfold d2Alpha
  omega

/-- If all reserved positions belong to regular bins, the retained chain
weight is exactly the full BF weight of those bins minus the one reserved
bonus per position, as in Proposition 4.11. -/
theorem d2_weight_eq_sub_reserved (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (d₀ f₁ : Option (Label I)) (hE : ∀ j ∈ E, ∃ i, finalDest I π j = C i) :
    d2RegularWeight (π := π) C E d₀ f₁ =
      (∑ i : Fin (n + 1), bfWeight I π d₀ f₁ (C i)) -
        ∑ j ∈ E, modifiedBonus I.size d₀ f₁ (π j) := by
  classical
  let bonus (j : Fin I.n) := modifiedBonus I.size d₀ f₁ (π j)
  let T (i : Fin (n + 1)) := E.filter (fun j => finalDest I π j = C i)
  have hlocal (i : Fin (n + 1)) :
      ((6 / 5) * bfLoad I π (C i) + retainedBonus I π d₀ f₁ E (C i)) +
        ∑ j ∈ T i, bonus j = bfWeight I π d₀ f₁ (C i) := by
    let R := receipts I π (C i).val I.n
    have hsub : T i ⊆ R := by
      intro j hj
      exact mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val (Finset.mem_filter.mp hj).2).symm⟩
    have hdiff : R \ T i = R \ E := by
      ext j
      simp only [T, Finset.mem_sdiff, Finset.mem_filter]
      constructor
      · rintro ⟨hr, hn⟩
        exact ⟨hr, fun he => hn ⟨he, Fin.ext (mem_receipts.mp hr).2.symm⟩⟩
      · exact fun ⟨hr, hn⟩ => ⟨hr, fun he => hn he.1⟩
    have hs := Finset.sum_sdiff (f := bonus) hsub
    rw [hdiff] at hs
    unfold retainedBonus bfWeight bfLoad
    rw [load_eq_sum_receipts I π _ _ le_rfl]
    simp only [itemWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (_ + ∑ j ∈ R \ E, bonus j) + (∑ j ∈ T i, bonus j) = _ + ∑ j ∈ R, bonus j
    linarith only [hs]
  have heach : (∑ i : Fin (n + 1), ∑ j ∈ T i, bonus j) = ∑ j ∈ E, bonus j := by
    simp only [T, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨i, hi⟩ := hE j hj
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ hk
      have hn : finalDest I π j ≠ C k := fun he => hk (C.injective (he.symm.trans hi))
      simp [hn]
    · simp
  have hall := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n + 1)))) rfl (fun i _ => hlocal i)
  rw [Finset.sum_add_distrib, heach] at hall
  exact eq_sub_of_add_eq hall

/-- In the alpha-below-eight branch of D's small-OPT analysis, six
eligible successors already force at least five rank-four successors. -/
theorem d2_low_alpha_many_rank_four (C : Fin (n + 1) ↪ Fin (bins I π)) (E : Finset (Fin I.n))
    (mark : Option (Fin (n + 1) × Fin I.n))
    (hsix : 6 ≤ (d2Rank23 (π := π) C E mark).card + (d2Rank4 (π := π) C E mark).card)
    (hα : d2Alpha (π := π) C E mark < 8) : 5 ≤ (d2Rank4 (π := π) C E mark).card := by
  unfold d2Alpha at hα
  omega

end BFAbsolute.DosaSgall
