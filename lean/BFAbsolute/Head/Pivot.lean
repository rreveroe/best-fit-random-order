import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Head.Pivot

open scoped BigOperators

/-- The height at `i` is maximal among the next period's pre-drop heights,
including itself. With nonnegative period decline this also bounds every future height. -/
def ReferencePeak (n : ℕ) (H : ℕ → ℝ) (i : ℕ) : Prop :=
  ∀ k < n, H (i + k) ≤ H i

theorem referencePeak_future {n : ℕ} {H : ℕ → ℝ} {D : ℝ} {i : ℕ}
    (hn : 0 < n) (hD : 0 ≤ D) (hperiod : ∀ j, H (j + n) = H j - D)
    (hi : ReferencePeak n H i) (k : ℕ) : H (i + k) ≤ H i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < n
    · exact hi k hk
    · have heq : i + k = (i + (k - n)) + n := by omega
      rw [heq, hperiod]
      have h := ih (k - n) (by omega)
      linarith

theorem referencePeak_period {n : ℕ} {H : ℕ → ℝ} {D : ℝ}
    (hperiod : ∀ j, H (j + n) = H j - D) (i : ℕ) :
    ReferencePeak n H (i + n) ↔ ReferencePeak n H i := by
  have hshift (k : ℕ) : (i + n) + k = (i + k) + n := by omega
  simp [ReferencePeak, hshift, hperiod]

/-- Take the highest of the next `n - 1` positions. It dominates the repeated
starting position since the first step drops by at most the full period decline.
The remainder of its window is dominated by shifting back one period. -/
theorem another_referencePeak {n : ℕ} {H : ℕ → ℝ} {D : ℝ} {i : ℕ}
    (hn : 2 ≤ n) (hD : 0 ≤ D) (hperiod : ∀ j, H (j + n) = H j - D)
    (hstep : H i - D ≤ H (i + 1)) :
    ∃ k, 0 < k ∧ k < n ∧ ReferencePeak n H (i + k) := by
  have hnonempty : (Finset.Ico 1 n).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.Ico 1 n) (fun j => H (i + j)) hnonempty
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
  refine ⟨k, by omega, hk₂, fun t ht => ?_⟩
  rw [Nat.add_assoc]
  by_cases hbefore : k + t < n
  · exact hmax (k + t) (Finset.mem_Ico.mpr ⟨by omega, hbefore⟩)
  · by_cases hend : k + t = n
    · rw [hend, hperiod]
      exact hstep.trans (hmax 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
    · have heq : i + (k + t) = (i + (k + t - n)) + n := by omega
      rw [heq, hperiod]
      have h := hmax (k + t - n) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      linarith

/-- If the period decline is nonnegative and bounds every one-step drop,
there are at least two different reference peaks in one period. -/
theorem two_referencePeaks_of_height {n : ℕ} {H : ℕ → ℝ} {D : ℝ}
    (hn : 2 ≤ n) (hD : 0 ≤ D) (hperiod : ∀ j, H (j + n) = H j - D)
    (hstep : ∀ i, H i - D ≤ H (i + 1)) :
    ∃ i j : Fin n, i ≠ j ∧ ReferencePeak n H i ∧ ReferencePeak n H j := by
  have hnonempty : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range n) H hnonempty
  have hi' := Finset.mem_range.mp hi
  have hpeak : ReferencePeak n H i := by
    intro k hk
    by_cases hb : i + k < n
    · exact hmax _ (Finset.mem_range.mpr hb)
    · have heq : i + k = (i + k - n) + n := by omega
      rw [heq, hperiod]
      have h := hmax (i + k - n) (Finset.mem_range.mpr (by omega))
      linarith
  obtain ⟨k, hk₁, hk₂, hk⟩ := another_referencePeak hn hD hperiod (hstep i)
  by_cases hb : i + k < n
  · refine ⟨⟨i, hi'⟩, ⟨i + k, hb⟩, ?_, hpeak, hk⟩
    intro e
    have hval : i = i + k := congrArg Fin.val e
    omega
  · have heq : i + k = (i + k - n) + n := by omega
    rw [heq, referencePeak_period hperiod] at hk
    refine ⟨⟨i, hi'⟩, ⟨i + k - n, by omega⟩, ?_, hpeak, hk⟩
    intro e
    have hval : i = i + k - n := congrArg Fin.val e
    omega

/-- The slot visited at a given time in the repeated circle. -/
def slot (n : ℕ) [NeZero n] (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

@[simp] theorem slot_add_period (n : ℕ) [NeZero n] (i : ℕ) :
    slot n (i + n) = slot n i := by
  apply Fin.ext
  exact Nat.add_mod_right _ _

@[simp] theorem slot_val {n : ℕ} [NeZero n] (i : Fin n) : slot n i = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

/-- Height just before the drop at time `i`; block zero starts at height zero. -/
noncomputable def height {n : ℕ} [NeZero n] (gain drop : Fin n → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range i, (gain (slot n j) - drop (slot n j))) + gain (slot n i)

/-- Net decline after one complete cycle. -/
noncomputable def cycleDecline {n : ℕ} (gain drop : Fin n → ℝ) : ℝ :=
  (∑ j, drop j) - ∑ j, gain j

theorem height_succ {n : ℕ} [NeZero n] (gain drop : Fin n → ℝ) (i : ℕ) :
    height gain drop (i + 1) = height gain drop i - drop (slot n i) + gain (slot n (i + 1)) := by
  rw [height, height, Finset.sum_range_succ]
  abel

theorem height_period {n : ℕ} [NeZero n] (gain drop : Fin n → ℝ) (i : ℕ) :
    height gain drop (i + n) = height gain drop i - cycleDecline gain drop := by
  induction i with
  | zero =>
    have hsum (f : Fin n → ℝ) : (∑ j, f j) = ∑ j ∈ Finset.range n, f (slot n j) := by
      simpa only [slot_val] using (Fin.sum_univ_eq_sum_range (fun j => f (slot n j)) (n := n))
    simp only [height, Finset.range_zero, Finset.sum_empty, zero_add,
      cycleDecline, Finset.sum_sub_distrib]
    have hslot : slot n n = slot n 0 := by simpa only [Nat.zero_add] using slot_add_period n 0
    rw [hsum drop, hsum gain, hslot]
    abel
  | succ i ih =>
    rw [show i + 1 + n = i + n + 1 by omega, height_succ, height_succ gain drop i, ih,
      slot_add_period, show i + n + 1 = i + 1 + n by omega, slot_add_period]
    abel

/-- Two distinct reference peaks among the pre-drop heights. This applies to
one virtual drop of size `d` and all real drops strictly smaller than `d`;
only the weak upper bound on each drop is needed here. -/
theorem two_referencePeaks {n : ℕ} [NeZero n] {gain drop : Fin n → ℝ} {d : ℝ}
    (hn : 2 ≤ n) (hd : 0 ≤ d) (hg : ∀ j, 0 ≤ gain j) (hb : ∀ j, drop j ≤ d)
    (hD : d ≤ cycleDecline gain drop) :
    ∃ i j : Fin n, i ≠ j ∧ ReferencePeak n (height gain drop) i ∧
      ReferencePeak n (height gain drop) j := by
  refine two_referencePeaks_of_height hn (hd.trans hD) (height_period gain drop) fun i => ?_
  rw [height_succ]
  linarith only [hg (slot n (i + 1)), hb (slot n i), hD]

/-- Return offsets in a single period identify their slots uniquely. -/
private theorem slot_offset_inj {n : ℕ} [NeZero n] (i : ℕ) {j k : ℕ}
    (hj : j < n) (hk : k < n) (he : slot n (i + j) = slot n (i + k)) : j = k := by
  have h : i + j ≡ i + k [MOD n] := congrArg Fin.val he
  have h' : j % n = k % n := h.add_left_cancel' i
  simpa only [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] using h'

/-- Height at the end of block `i + k` relative to just after the drop at `i`.
The linear word after deleting the drop at `i` uses offsets `1 ≤ k ≤ n`;
its last block ends just before the deleted slot is reached again. -/
noncomputable def cutHeight {n : ℕ} [NeZero n] (gain drop : Fin n → ℝ)
    (i : Fin n) (k : ℕ) : ℝ :=
  height gain drop (i.val + k) - height gain drop i + drop i

/-- The empty prefix and all block ends of the cut word have height at most `d`.
When the steps inside each block are nonnegative, this tests its entire peak:
within a block the endpoint is highest and every intervening drop is nonpositive. -/
def CutGood {n : ℕ} [NeZero n] (gain drop : Fin n → ℝ) (i : Fin n) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ k, 0 < k → k ≤ n → cutHeight gain drop i k ≤ d

open Classical in
/-- Swapping the cut slot with the virtual slot makes only one possible change
in the cut word: the old virtual drop, if traversed, refunds `drop v - drop i`. -/
theorem cutHeight_swap {n : ℕ} [NeZero n] (gain drop : Fin n → ℝ) (i v : Fin n)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    cutHeight gain (drop ∘ Equiv.swap i v) i k = cutHeight gain drop i k +
      (if ∃ j, 0 < j ∧ j < k ∧ slot n (i.val + j) = v then drop v - drop i else 0) := by
  classical
  have hcut (a : Fin n → ℝ) (j : ℕ) :
      cutHeight gain a i (j + 1) =
        cutHeight gain a i j - a (slot n (i.val + j)) + gain (slot n (i.val + j + 1)) := by
    unfold cutHeight
    rw [← Nat.add_assoc, height_succ]
    abel
  induction k with
  | zero => omega
  | succ k ih =>
    rw [hcut, hcut]
    by_cases hz : k = 0
    · subst k
      simp [cutHeight]
    · have hki : slot n (i.val + k) ≠ i := by
        intro he
        have he' : slot n (i.val + k) = slot n (i.val + 0) := by simpa using he
        exact hz (slot_offset_inj i.val (by omega) (by omega) he')
      rw [ih (by omega) (by omega)]
      by_cases hkv : slot n (i.val + k) = v
      · have hbefore : ¬ ∃ j, 0 < j ∧ j < k ∧ slot n (i.val + j) = v := by
          rintro ⟨j, _, hjk, hj⟩
          have he := slot_offset_inj i.val (by omega) (by omega) (hj.trans hkv.symm)
          omega
        have hafter : ∃ j, 0 < j ∧ j < k + 1 ∧ slot n (i.val + j) = v :=
          ⟨k, by omega, by omega, hkv⟩
        simp only [hkv, Function.comp_apply, Equiv.swap_apply_right, if_neg hbefore, if_pos hafter]
        abel
      · have hsame : (∃ j, 0 < j ∧ j < k + 1 ∧ slot n (i.val + j) = v) ↔
            (∃ j, 0 < j ∧ j < k ∧ slot n (i.val + j) = v) := by
          constructor
          · rintro ⟨j, hj₀, hj, hv⟩
            have hne : j ≠ k := fun e => hkv (e ▸ hv)
            exact ⟨j, hj₀, by omega, hv⟩
          · rintro ⟨j, hj₀, hj, hv⟩
            exact ⟨j, hj₀, by omega, hv⟩
        simp only [hsame, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hki hkv]
        abel

/-- Moving the virtual drop to a reference peak by one swap makes a good cut. -/
theorem cutGood_swap_of_referencePeak {n : ℕ} [NeZero n] {gain drop : Fin n → ℝ}
    {i v : Fin n} {d : ℝ} (hd : 0 ≤ d) (hv : drop v = d) (hi : drop i ≤ d)
    (hD : 0 ≤ cycleDecline gain drop) (hp : ReferencePeak n (height gain drop) i) :
    CutGood gain (drop ∘ Equiv.swap i v) i d := by
  refine ⟨hd, fun k hk hkn => ?_⟩
  rw [cutHeight_swap gain drop i v k hk hkn]
  have h := referencePeak_future (by omega) hD (height_period gain drop) hp k
  unfold cutHeight
  split <;> linarith only [h, hi, hv]

/-- A fixed assignment with virtual slot `v` has two distinct destinations
at which swapping in the virtual drop makes the resulting cut good. -/
theorem two_good_swap_positions {n : ℕ} [NeZero n] {gain drop : Fin n → ℝ}
    {v : Fin n} {d : ℝ} (hn : 2 ≤ n) (hd : 0 ≤ d) (hg : ∀ j, 0 ≤ gain j)
    (hv : drop v = d) (hb : ∀ j, drop j ≤ d) (hD : d ≤ cycleDecline gain drop) :
    ∃ i j : Fin n, i ≠ j ∧ CutGood gain (drop ∘ Equiv.swap i v) i d ∧
      CutGood gain (drop ∘ Equiv.swap j v) j d := by
  obtain ⟨i, j, hij, hi, hj⟩ := two_referencePeaks hn hd hg hb hD
  exact ⟨i, j, hij, cutGood_swap_of_referencePeak hd hv (hb i) (hd.trans hD) hi,
    cutGood_swap_of_referencePeak hd hv (hb j) (hd.trans hD) hj⟩

end BFAbsolute.Head.Pivot
