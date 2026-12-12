import BFAbsolute.Prefix.Sampling
import BFAbsolute.Cut.Return

namespace BFAbsolute.Prefix

open BFShared
open scoped BigOperators

/-- The prefix total from the original clock equals the sum over its finite tuple. -/
theorem height_wordStep_eq_sum_cast {m n : ℕ} (w : Fin n → ℝ) (h : m ≤ n) :
    height (wordStep w) m = ∑ j : Fin m, w (j.castLE h) := by
  rw [height, ← Fin.sum_univ_eq_sum_range (wordStep w) m]
  exact Finset.sum_congr rfl (fun i _ => wordStep_val w (i.castLE h))

theorem permMean_eq_expect (I : Instance) (g : Order I → ℝ) :
    permMean I g = 𝔼 π : Order I, g π := by
  rw [Fintype.expect_eq_sum_div_card]
  rfl

/-- Finite-horizon comparison between sampling without and with replacement,
for the maximum over all prefixes including the empty one. -/
theorem fin_permutation_peak_le_iid {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (𝔼 π : Equiv.Perm (Fin n), peak (wordStep (fun j => x (π j))) n) ≤ iidMean x n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hunt_dyson_of_invariant _ (fin_perm_position_invariant n x)]
  have hiid := hunt_dyson_of_invariant (fun w : Fin n → Fin n => fun j => x (w j)) (iid_position_invariant x n)
  simp only [peak_wordStep_eq_iidPeak] at hiid
  rw [show iidMean x n = (𝔼 w : Fin n → Fin n, iidPeak x n w) by rfl, hiid]
  apply Finset.sum_le_sum
  intro t ht
  have hm : t + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hleft (π : Equiv.Perm (Fin n)) : max (height (wordStep (fun j => x (π j))) (t + 1)) 0 = prefixPositive x hm π := by
    rw [height_wordStep_eq_sum_cast _ hm]
    rfl
  have hright (w : Fin n → Fin n) :
      max (height (wordStep (fun j => x (w j))) (t + 1)) 0 = tuplePositive x (fun j => w (j.castLE hm)) := by
    rw [height_wordStep_eq_sum_cast _ hm]
    rfl
  simp only [hleft, hright, iid_prefix_average hm (tuplePositive x)]
  exact prefix_positive_le_iid x (Nat.succ_pos t) hm

theorem permutation_peak_le_iid (I : Instance) (x : Label I → ℝ) :
    permMean I (fun π => peak (wordStep (fun j => x (π j))) I.n) ≤ iidMean x I.n := by
  rw [permMean_eq_expect]
  exact fin_permutation_peak_le_iid I.n_pos x

/-- A finite signed increment array, not necessarily from a physical packing instance. -/
theorem fin_negative_drift {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (h : ∑ i, x i < 0) :
    (𝔼 π : Equiv.Perm (Fin n), peak (wordStep (fun j => x (π j))) n) ≤
      (∑ i, x i ^ 2) / (-2 * ∑ i, x i) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin n)
  have hμ : (𝔼 a : Fin n, x a) < 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_neg_of_neg_of_pos h hc
  have hd := iid_peak_le_drift x hμ n
  simp only [Fintype.expect_eq_sum_div_card] at hd
  rw [← mul_div_assoc, div_div_div_cancel_right₀ hc.ne'] at hd
  exact (fin_permutation_peak_le_iid hn x).trans hd

/-- ABS-IID. Uniform permutation peak with negative total drift. The denominator
is the total (not per-label) drift; the population cardinality cancels. -/
theorem negative_drift (I : Instance) (x : Label I → ℝ) (h : ∑ i, x i < 0) :
    permMean I (fun π => peak (wordStep (fun j => x (π j))) I.n) ≤
      (∑ i, x i ^ 2) / (-2 * ∑ i, x i) := by
  rw [permMean_eq_expect]
  exact fin_negative_drift I.n_pos x h

private theorem height_eq_prefixIncrement (I : Instance) (π : Order I) (q r : ℝ) {t : ℕ}
    (ht : t ≤ I.n) :
    height (wordStep (fun j => r * I.size (π j) - Cut.price q (I.size (π j)))) t =
      Cut.prefixIncrement I π q r t := by
  rw [height_wordStep_eq_sum_cast _ ht, Cut.prefixIncrement]
  let f (j : Fin I.n) : ℝ := r * I.size (π j) - Cut.price q (I.size (π j))
  change (∑ j : Fin t, f (j.castLE ht)) = ∑ j ∈ Cut.positions I t, f j
  apply Finset.sum_bij (fun j _ => j.castLE ht)
  · intro j _
    exact Cut.mem_positions.mpr j.isLt
  · intro a _ b _ he
    exact Fin.ext (congrArg (fun k : Fin I.n => k.val) he)
  · intro j hj
    refine ⟨⟨j.val, Cut.mem_positions.mp hj⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rfl

/-- The abstract all-prefix peak is exactly the peak used by the real-cut ledger. -/
theorem peak_eq_cut_maxPrefix (I : Instance) (π : Order I) (q r : ℝ) :
    peak (wordStep (fun j => r * I.size (π j) - Cut.price q (I.size (π j)))) I.n = Cut.maxPrefix I π q r := by
  unfold peak Cut.maxPrefix
  apply Finset.sup'_congr _ rfl
  intro t ht
  exact height_eq_prefixIncrement I π q r (Nat.le_of_lt_succ (Finset.mem_range.mp ht))

end BFAbsolute.Prefix
