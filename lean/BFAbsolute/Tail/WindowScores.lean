import BFAbsolute.Tail.WindowWidths

namespace BFAbsolute.Tail

open scoped BigOperators

/-- Place two disjoint families in adjacent windows, using their actual closed
endpoints. This is why expected rewards add without any stochastic independence. -/
theorem IntervalPack.splice {p : ℕ → ℕ → Prop} {l m n i j : ℕ} (hl : l ≤ m)
    (hn : m ≤ n) (ha : IntervalPack p m l i) (hb : IntervalPack p n m j) : IntervalPack p n l (i + j) := by
  induction ha with
  | empty lo =>
    simpa only [Nat.zero_add] using hb.lower_start hl
  | @cons lo a b z ha hab hbm hgood _ ih =>
    have hr := ih (Nat.succ_le_of_lt hbm)
    have he := IntervalPack.cons ha hab (hbm.trans_le hn) hgood hr
    simpa only [Nat.succ_add] using he

noncomputable def blockScore (p : ℕ → ℕ → Prop) (lo m : ℕ) : ℕ := earliestScore p (lo + m) lo m

noncomputable def windowScoreSum (p : ℕ → ℕ → Prop) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | lo, m :: ms => blockScore p lo m + windowScoreSum p (lo + m) ms

theorem windowScoreSum_pack (p : ℕ → ℕ → Prop) (lo : ℕ) (ms : List ℕ) :
    IntervalPack p (lo + ms.sum) lo (windowScoreSum p lo ms) := by
  induction ms generalizing lo with
  | nil => exact .empty _
  | cons m ms ih =>
    have he := (earliest_finish_optimal p (lo + m) lo m (by omega)).1
    have hp := IntervalPack.splice (Nat.le_add_right lo m) (Nat.le_add_right (lo + m) ms.sum) he (ih (lo + m))
    simpa only [Nat.add_assoc, List.sum_cons, windowScoreSum, blockScore] using hp

theorem windowScoreSum_le (p : ℕ → ℕ → Prop) (lo : ℕ) (ms : List ℕ) :
    windowScoreSum p lo ms ≤ blockScore p lo ms.sum :=
  (earliest_finish_optimal p (lo + ms.sum) lo ms.sum (by omega)).2 _ (windowScoreSum_pack p lo ms)

/-- Aggregate marginal means over adjacent fixed windows; `r` need not be
optimal, and need not be calculated from a product law on the whole suffix. -/
theorem mean_windows_le_block {Ω : Type*} [Fintype Ω] (p : Ω → ℕ → ℕ → Prop) (r : ℝ)
    (lo : ℕ) (ms : List ℕ)
    (h : ∀ m ∈ ms, ∀ j : ℕ, lo ≤ j → j + m ≤ lo + ms.sum →
      (m : ℝ) * r ≤ 𝔼 ω : Ω, (blockScore (p ω) j m : ℝ)) :
    (ms.sum : ℝ) * r ≤ 𝔼 ω : Ω, (blockScore (p ω) lo ms.sum : ℝ) := by
  have hsum : (ms.sum : ℝ) * r ≤ 𝔼 ω : Ω, (windowScoreSum (p ω) lo ms : ℝ) := by
    induction ms generalizing lo with
    | nil => simp [windowScoreSum]
    | cons m ms ih =>
      have ha := h m (by simp) lo le_rfl (by simp)
      have hb := ih (lo + m) (fun t ht j hj hj' => h t (List.mem_cons_of_mem _ ht) j (by omega)
        (by simpa only [List.sum_cons, Nat.add_assoc] using hj'))
      simp only [windowScoreSum, Nat.cast_add, List.sum_cons, Finset.expect_add_distrib, add_mul]
      exact add_le_add ha hb
  refine hsum.trans (Finset.expect_le_expect fun ω _ => ?_)
  change (windowScoreSum (p ω) lo ms : ℝ) ≤ (blockScore (p ω) lo ms.sum : ℝ)
  exact_mod_cast windowScoreSum_le (p ω) lo ms

end BFAbsolute.Tail
