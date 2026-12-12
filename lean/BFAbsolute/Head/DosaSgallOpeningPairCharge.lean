import BFAbsolute.Head.DosaSgallStructureD2
import BFAbsolute.Head.DosaSgallLastWeight

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} {n : ℕ}

/-- The stronger predecessor estimate uses only the refused opening pair,
not an upper bound on the terminal bin's final load. -/
theorem prior_load_of_light_opening_pair {a b : Fin (bins I π)} {c d : Fin I.n}
    (e : D1Edge I π a b c d) {x : ℝ}
    (hPair : I.size (π c) + I.size (π d) = 2 / 3 - 2 * x) : 2 / 3 + x < bfLoad I π a := by
  obtain ⟨hc, hd⟩ := d1_opening_nonsmall e
  have hc' := (d1_medium_refusal e hc).2
  have hd' := (d1_medium_refusal e hd).2
  linarith only [hPair, hc', hd']

private theorem edge_middle_lt (i : Fin n) : i.castSucc < i.succ := by
  change i.val < i.val + 1
  omega

private theorem edge_left_ne_last (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro he
  have h : i.val = n := congrArg Fin.val he
  exact i.isLt.ne h

/-- Opening-pair form of D.2/Proposition 4.11(ii). If the terminal pair
is light but there is a third medium receipt, its scaled volume adds the
extra fifth; the earlier enhanced edges pay the shortfall of the pair. -/
theorem terminal_rank_three_of_opening_pair_charge
    {C : Fin (n + 1) ↪ Fin (bins I π)} {E : Finset (Fin I.n)} (h : D2Trace I π C E)
    (d₀ f₁ : Option (Label I)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 12)
    (hEarly : ∀ i : Fin (n + 1), i ≠ Fin.last n → 2 / 3 + x ≤ bfLoad I π (C i))
    (hExtra : 2 / 3 - 2 * x + 1 / 6 ≤ bfLoad I π (C (Fin.last n)))
    (hα : 8 ≤ d2Alpha (π := π) C E none) :
    (n + 1 : ℝ) ≤ d2RegularWeight (π := π) C E d₀ f₁ := by
  classical
  let A := d2Rank23 (π := π) C E none
  let B := d2Rank4 (π := π) C E none
  let w := d2EdgeCharge (π := π) C E d₀ f₁
  have hpay (i : Fin n) :
      1 + (if i ∈ A then (3 / 5 : ℝ) * x else 0) +
        (if i ∈ B then (3 / 10 : ℝ) * x else 0) ≤ w i := by
    obtain ⟨c, d, he⟩ := h.ordered_edges i.castSucc i.succ (edge_middle_lt i)
    have hleft := hEarly i.castSucc (edge_left_ne_last i)
    by_cases hElig : d2Eligible (π := π) C E none i
    · have hright := hEarly i.succ hElig.1
      have hdis : Disjoint (d1Medium I π (C i.succ)) E :=
        Finset.disjoint_left.mpr (fun j hj hJ => Finset.disjoint_left.mp hElig.2.1 (Finset.mem_filter.mp hj).1 hJ)
      have hpay := d1_actual_charge he d₀ f₁ hx hx' hleft hright hdis
      rcases d1_rank_cases he with hr | hr | hr
      · simpa [A, B, d2Rank23, d2Rank4, hElig, hr, w, d2EdgeCharge] using hpay.1 (Or.inl hr)
      · simpa [A, B, d2Rank23, d2Rank4, hElig, hr, w, d2EdgeCharge] using hpay.1 (Or.inr hr)
      · simpa [A, B, d2Rank23, d2Rank4, hElig, hr, w, d2EdgeCharge] using hpay.2 hr
    · obtain ⟨u, v, huv, hu, hv⟩ := h.paid_two i
      have hpart (j : Fin I.n) (hj : j ∈ d1Medium I π (C i.succ) \ E) :
          j ∈ receipts I π (C i.succ).val I.n \ E :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).1, (Finset.mem_sdiff.mp hj).2⟩
      have htwo : ChargingEdge I π E (C i.castSucc) (C i.succ) :=
        ⟨u, v, huv, hpart u hu, hpart v hv,
          (d1_medium_refusal he (Finset.mem_sdiff.mp hu).1).1,
          (d1_medium_refusal he (Finset.mem_sdiff.mp hv).1).1⟩
      have hb := charge_successor I π d₀ f₁ E (C i.castSucc) (C i.succ) (by linarith only [hleft, hx]) htwo
      simpa [A, B, d2Rank23, d2Rank4, hElig, w] using hb
  let tail := (6 / 5 : ℝ) * bfLoad I π (C (Fin.last n)) - 1 / 5
  have ht : 4 / 5 - (12 / 5) * x ≤ tail := by dsimp only [tail]; linarith only [hExtra]
  have hs := light_last_weight_sum Finset.univ A B (Finset.subset_univ _) (Finset.subset_univ _) x tail w ht
    (fun i _ => hpay i)
  have hα' : (8 : ℝ) ≤ (d2Alpha (π := π) C E none : ℝ) := by exact_mod_cast hα
  have hterm := (light_last_thresholds (n + 1) _ x _ hx hx' (by
    simpa [d2Alpha, A, B, Nat.cast_add, Nat.cast_mul] using hs)).2 hα'
  have hFirst : 0 ≤ retainedBonus I π d₀ f₁ E (C 0) := by
    exact Finset.sum_nonneg fun j _ => (bonusFloor_nonneg _).trans
      (bonusFloor_le_modifiedBonus _ _ _ _ (I.size_pos (π j)).le)
  rw [d2_regular_weight_eq]
  dsimp only [tail, w] at hterm
  linarith only [hterm, hFirst]

end BFAbsolute.DosaSgall
