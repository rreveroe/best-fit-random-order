import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.RingNF

/-! The sharp finite prefix bound in last-gate-probability §2.
`T` is the upper bound on the total (in the application, `-h + U(h)`). -/

namespace BFAbsolute.Rank78

open Finset
open scoped BigOperators

noncomputable section

/-- The scale factor `h/k` transfers the coordinate, positive-part, and total
bounds. The only premise specific to the fee budgets is the ratio comparison. -/
theorem rank78_scale_bounds {n h k : ℕ} {U : ℕ → ℝ} {x : Fin n → ℝ}
    (hh : 0 < h) (hhk : h ≤ k) (hU : U k / (k : ℝ) ≤ U h / (h : ℝ))
    (hlo : ∀ i, -2 ≤ x i) (hhi : ∀ i, x i ≤ 2)
    (hpos : (∑ i, max 0 (x i)) ≤ 2 * (k : ℝ))
    (htot : (∑ i, x i) ≤ -(k : ℝ) + U k) :
    let s := (h : ℝ) / (k : ℝ)
    (∀ i, -2 ≤ s * x i ∧ s * x i ≤ 2) ∧
    (∑ i, max 0 (s * x i)) ≤ 2 * (h : ℝ) ∧
    (∑ i, s * x i) ≤ -(h : ℝ) + U h := by
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hhk' : (h : ℝ) ≤ k := by exact_mod_cast hhk
  have hk' : 0 < (k : ℝ) := hh'.trans_le hhk'
  let s := (h : ℝ) / (k : ℝ)
  change (∀ i, -2 ≤ s * x i ∧ s * x i ≤ 2) ∧
    (∑ i, max 0 (s * x i)) ≤ 2 * (h : ℝ) ∧
    (∑ i, s * x i) ≤ -(h : ℝ) + U h
  have hs : 0 ≤ s := div_nonneg hh'.le hk'.le
  have hs₁ : s ≤ 1 := (div_le_iff₀ hk').2 (by simpa using hhk')
  have hsk : s * (k : ℝ) = (h : ℝ) := div_mul_cancel₀ _ hk'.ne'
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hi := mul_le_mul_of_nonneg_left (hlo i) hs
    linarith only [hi, hs₁]
  · have hi := mul_le_mul_of_nonneg_left (hhi i) hs
    linarith only [hi, hs₁]
  · have hmax (i : Fin n) : max 0 (s * x i) = s * max 0 (x i) := by
      by_cases hi : 0 ≤ x i
      · rw [max_eq_right (mul_nonneg hs hi), max_eq_right hi]
      · have hi' := le_of_not_ge hi
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs hi'), max_eq_left hi', mul_zero]
    simp_rw [hmax]
    rw [← mul_sum]
    have hp := mul_le_mul_of_nonneg_left hpos hs
    linarith only [hp, hsk]
  · rw [← mul_sum]
    have hu : s * U k ≤ U h := calc
      s * U k = (h : ℝ) * (U k / (k : ℝ)) := by
        simp only [s, div_eq_mul_inv]
        ring
      _ ≤ (h : ℝ) * (U h / (h : ℝ)) := mul_le_mul_of_nonneg_left hU hh'.le
      _ = U h := by rw [mul_comm, div_mul_cancel₀ _ hh'.ne']
    have ht := mul_le_mul_of_nonneg_left htot hs
    linarith only [ht, hu, hsk]

/-- Upper bound on the sum of any `r` coordinates of an admissible vector. -/
def rank78PrefixBound (n h : ℕ) (T : ℝ) (r : ℕ) : ℝ :=
  min (2 * (r : ℝ)) (min (2 * (h : ℝ)) (T + 2 * ((n : ℝ) - r)))

/-- Bounds on all subsets, so the upper bound does not require sorting the input. -/
theorem sum_subset_le_rank78PrefixBound {n h : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hlo : ∀ i, -2 ≤ x i) (hhi : ∀ i, x i ≤ 2)
    (hpos : (∑ i, max 0 (x i)) ≤ 2 * (h : ℝ)) (htotal : (∑ i, x i) ≤ T)
    (s : Finset (Fin n)) :
    (∑ i ∈ s, x i) ≤ rank78PrefixBound n h T s.card := by
  classical
  unfold rank78PrefixBound
  refine le_min ?_ (le_min ?_ ?_)
  · calc
      (∑ i ∈ s, x i) ≤ ∑ _i ∈ s, (2 : ℝ) := sum_le_sum fun i _ => hhi i
      _ = 2 * (s.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
  · calc
      (∑ i ∈ s, x i) ≤ ∑ i ∈ s, max 0 (x i) :=
        sum_le_sum fun i _ => le_max_right _ _
      _ ≤ ∑ i, max 0 (x i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => le_max_left _ _
      _ ≤ _ := hpos
  · have hcard : s.card ≤ n := by simpa using card_le_univ s
    have hc : ((sᶜ).card : ℝ) = (n : ℝ) - s.card := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub hcard]
    have hneg : ((sᶜ).card : ℝ) * (-2) ≤ ∑ i ∈ sᶜ, x i := by
      calc
        _ = ∑ _i ∈ sᶜ, (-2 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun i _ => hlo i
    have hsplit := s.sum_add_sum_compl x
    rw [hc] at hneg
    linarith only [hsplit, hneg, htotal]

/-- At / after the first `h` coordinates, fill the negative mass from the right.
The last `n - 1 - i` coordinates can absorb at most twice that number. -/
noncomputable def rank78Comparator (n h : ℕ) (T : ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < h then 2
  else -min 2 (max 0 (2 * (h : ℝ) - T - 2 * ((n : ℝ) - ((i : ℕ) + 1))))

/-- The first `r` actual indices, embedded in the common padded length. -/
def rank78Prefix {n r : ℕ} (hr : r ≤ n) : Finset (Fin n) :=
  univ.map (Fin.castLEEmb hr)

@[simp] theorem card_rank78Prefix {n r : ℕ} (hr : r ≤ n) :
    (rank78Prefix hr).card = r := by simp [rank78Prefix]

private theorem rank78PrefixBound_of_le {n h r : ℕ} {T : ℝ}
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h)) (hrh : r ≤ h) :
    rank78PrefixBound n h T r = 2 * (r : ℝ) := by
  have hrh' : (r : ℝ) ≤ h := by exact_mod_cast hrh
  unfold rank78PrefixBound
  exact min_eq_left (le_min (by linarith) (by linarith))

private theorem rank78PrefixBound_of_ge {n h r : ℕ} {T : ℝ} (hhr : h ≤ r) :
    rank78PrefixBound n h T r =
      2 * (h : ℝ) - max 0 (2 * (h : ℝ) - T - 2 * ((n : ℝ) - r)) := by
  have hhr' : (h : ℝ) ≤ r := by exact_mod_cast hhr
  have hmin : min (2 * (h : ℝ)) (T + 2 * ((n : ℝ) - r)) ≤ 2 * (r : ℝ) :=
    (min_le_left _ _).trans (by linarith only [hhr'])
  unfold rank78PrefixBound
  rw [min_eq_right hmin]
  by_cases ha : 2 * (h : ℝ) ≤ T + 2 * ((n : ℝ) - r)
  · rw [min_eq_left ha, max_eq_left (by linarith : 2 * (h : ℝ) - T - 2 * ((n : ℝ) - r) ≤ 0)]
    ring
  · have ha' := (lt_of_not_ge ha).le
    rw [min_eq_right ha', max_eq_right (by linarith : 0 ≤ 2 * (h : ℝ) - T - 2 * ((n : ℝ) - r))]
    ring

private theorem rank78_clip_step (a : ℝ) :
    max 0 (a + 2) - max 0 a = min 2 (max 0 (a + 2)) := by
  by_cases ha : 0 ≤ a
  · rw [max_eq_right ha, max_eq_right (by linarith : 0 ≤ a + 2), min_eq_left (by linarith : 2 ≤ a + 2)]
    ring
  · rw [max_eq_left (le_of_not_ge ha), sub_zero]
    exact (min_eq_right (max_le (by norm_num) (by linarith))).symm

private theorem rank78Comparator_eq_step {n h : ℕ} {T : ℝ}
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h)) (i : Fin n) :
    rank78Comparator n h T i =
      rank78PrefixBound n h T ((i : ℕ) + 1) - rank78PrefixBound n h T i := by
  unfold rank78Comparator
  split_ifs with hi
  · rw [rank78PrefixBound_of_le hfit hi.le, rank78PrefixBound_of_le hfit (Nat.succ_le_of_lt hi)]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    ring
  · rw [rank78PrefixBound_of_ge (le_of_not_gt hi),
        rank78PrefixBound_of_ge (show h ≤ (i : ℕ) + 1 by omega)]
    simp only [Nat.cast_succ, Nat.cast_add, Nat.cast_one]
    let a : ℝ := 2 * (h : ℝ) - T - 2 * ((n : ℝ) - (i : ℕ))
    have ha : 2 * (h : ℝ) - T - 2 * ((n : ℝ) - ((i : ℕ) + 1 : ℝ)) = a + 2 := by
      dsimp [a]
      ring
    rw [ha, ← rank78_clip_step a]
    change -(max 0 (a + 2) - max 0 a) =
      (2 * (h : ℝ) - max 0 (a + 2)) - (2 * (h : ℝ) - max 0 a)
    ring

/-- Every prefix attains the envelope simultaneously. The capacity hypothesis
says that the `n-h` nonpositive positions have room for the negative mass. -/
theorem sum_rank78Comparator_prefix {n h r : ℕ} {T : ℝ}
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h)) (hr : r ≤ n) :
    (∑ i ∈ rank78Prefix hr, rank78Comparator n h T i) = rank78PrefixBound n h T r := by
  rw [rank78Prefix, sum_map]
  have h0 : rank78PrefixBound n h T 0 = 0 := by
    rw [rank78PrefixBound_of_le hfit (Nat.zero_le h)]
    simp
  calc
    (∑ i : Fin r, rank78Comparator n h T (Fin.castLEEmb hr i)) =
        ∑ i : Fin r, (rank78PrefixBound n h T ((i : ℕ) + 1) - rank78PrefixBound n h T i) := by
      refine sum_congr rfl fun i _ => ?_
      simpa only [Fin.coe_castLEEmb, Fin.coe_castLE] using
        rank78Comparator_eq_step hfit (Fin.castLEEmb hr i)
    _ = _ := by
      clear hr
      induction r with
      | zero => simp [h0]
      | succ r ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.coe_castSucc, Fin.val_last]
          rw [ih]
          ring

/-- In particular, the comparator's total is exactly the intended upper bound. -/
theorem sum_rank78Comparator {n h : ℕ} {T : ℝ}
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h)) (hT : T ≤ 2 * (h : ℝ)) :
    (∑ i : Fin n, rank78Comparator n h T i) = T := by
  have hprefix : rank78Prefix (le_refl n) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    simp
  rw [← hprefix, sum_rank78Comparator_prefix hfit]
  have hn' : (h : ℝ) ≤ n := by linarith only [hfit, hT]
  unfold rank78PrefixBound
  rw [sub_self, mul_zero, add_zero, min_eq_right hT, min_eq_right (hT.trans (by linarith))]

/-- The comparator lies in the coordinate box. -/
theorem rank78Comparator_bounds (n h : ℕ) (T : ℝ) (i : Fin n) :
    -2 ≤ rank78Comparator n h T i ∧ rank78Comparator n h T i ≤ 2 := by
  unfold rank78Comparator
  split_ifs
  · norm_num
  · constructor
    · exact neg_le_neg (min_le_left _ _)
    · have ha : (0 : ℝ) ≤ min 2 (max 0 (2 * (h : ℝ) - T - 2 * ((n : ℝ) - ((i : ℕ) + 1)))) :=
        le_min (by norm_num) (le_max_left _ _)
      linarith

/-- The comparator is sorted in nonincreasing order. -/
theorem antitone_rank78Comparator (n h : ℕ) (T : ℝ) :
    Antitone (rank78Comparator n h T) := by
  intro i j hij
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  by_cases hi : (i : ℕ) < h
  · rw [show rank78Comparator n h T i = 2 by simp [rank78Comparator, hi]]
    exact (rank78Comparator_bounds n h T j).2
  · have hj : ¬ (j : ℕ) < h := by omega
    simp only [rank78Comparator, if_neg hi, if_neg hj]
    apply neg_le_neg
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    have hijR : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij'
    linarith

/-- The positive-part sum is exactly `2h` whenever the positive block fits. -/
theorem sum_rank78Comparator_pos {n h : ℕ} (T : ℝ) (hhn : h ≤ n) :
    (∑ i : Fin n, max 0 (rank78Comparator n h T i)) = 2 * (h : ℝ) := by
  have hs : rank78Prefix hhn = univ.filter (fun i : Fin n => (i : ℕ) < h) := by
    ext i
    rw [rank78Prefix, mem_map, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      have he : (j : ℕ) = (i : ℕ) := congrArg Fin.val hj
      exact he ▸ j.isLt
    · intro hi
      exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
  have heq (i : Fin n) : max 0 (rank78Comparator n h T i) =
      if (i : ℕ) < h then 2 else 0 := by
    unfold rank78Comparator
    split_ifs
    · norm_num
    · have ha : (0 : ℝ) ≤ min 2 (max 0 (2 * (h : ℝ) - T - 2 * ((n : ℝ) - ((i : ℕ) + 1)))) :=
        le_min (by norm_num) (le_max_left _ _)
      exact max_eq_left (neg_nonpos.mpr ha)
  simp_rw [heq]
  rw [← Finset.sum_filter, ← hs]
  simp [nsmul_eq_mul, mul_comm]

/-- All subsets are dominated by the comparator's sorted prefix of equal size. -/
theorem sum_subset_le_rank78Comparator {n h : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hlo : ∀ i, -2 ≤ x i) (hhi : ∀ i, x i ≤ 2)
    (hpos : (∑ i, max 0 (x i)) ≤ 2 * (h : ℝ)) (htotal : (∑ i, x i) ≤ T)
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h)) (s : Finset (Fin n)) :
    (∑ i ∈ s, x i) ≤ ∑ i ∈ rank78Prefix (show s.card ≤ n by simpa using card_le_univ s),
      rank78Comparator n h T i := by
  rw [sum_rank78Comparator_prefix hfit]
  exact sum_subset_le_rank78PrefixBound hlo hhi hpos htotal s

/-- Index-by-index form of the comparator. `q` is the length of the full
negative tail and `a` is its preceding remainder's magnitude. When `a = 0`
the possible remainder index is simply another zero. -/
theorem rank78Comparator_blocks {n h q : ℕ} {T a : ℝ}
    (hD : 2 * (h : ℝ) - T = 2 * (q : ℝ) + a) (ha : 0 ≤ a) (ha₂ : a < 2)
    (i : Fin n) : rank78Comparator n h T i =
      if (i : ℕ) < h then 2
      else if n ≤ (i : ℕ) + q then -2
      else if n = (i : ℕ) + q + 1 then -a
      else 0 := by
  unfold rank78Comparator
  by_cases hi : (i : ℕ) < h
  · simp [hi]
  simp only [if_neg hi, hD]
  let z : ℝ := 2 * (q : ℝ) + a - 2 * ((n : ℝ) - ((i : ℕ) + 1))
  change -min 2 (max 0 z) = _
  by_cases ht : n ≤ (i : ℕ) + q
  · have ht' : (n : ℝ) ≤ ((i : ℕ) : ℝ) + (q : ℝ) := by exact_mod_cast ht
    have hz : 2 ≤ z := by dsimp [z]; linarith only [ht', ha]
    simp [ht, max_eq_right ((by norm_num : (0 : ℝ) ≤ 2).trans hz), min_eq_left hz]
  · by_cases hr : n = (i : ℕ) + q + 1
    · have hr' : (n : ℝ) = ((i : ℕ) : ℝ) + (q : ℝ) + 1 := by exact_mod_cast hr
      have hz : z = a := by dsimp [z]; linarith only [hr']
      simp [ht, hr, hz, max_eq_right ha, min_eq_right ha₂.le]
    · have hl : (i : ℕ) + q + 2 ≤ n := by omega
      have hl' : ((i : ℕ) : ℝ) + (q : ℝ) + 2 ≤ n := by exact_mod_cast hl
      have hz : z ≤ 0 := by dsimp [z]; linarith only [hl', ha₂]
      simp [ht, hr, max_eq_left hz]

/-- Every nonnegative negative-side budget admits the quotient and remainder
used in `rank78Comparator_blocks`, including real (not just integer) totals. -/
theorem exists_rank78Comparator_remainder {h : ℕ} {T : ℝ} (hT : T ≤ 2 * (h : ℝ)) :
    ∃ (q : ℕ) (a : ℝ), 2 * (h : ℝ) - T = 2 * (q : ℝ) + a ∧ 0 ≤ a ∧ a < 2 := by
  let d : ℝ := (2 * (h : ℝ) - T) / 2
  let q : ℕ := Nat.floor d
  have hd : 0 ≤ d := by dsimp [d]; linarith only [hT]
  have hq₁ : (q : ℝ) ≤ d := Nat.floor_le hd
  have hq₂ : d < (q : ℝ) + 1 := Nat.lt_floor_add_one d
  refine ⟨q, 2 * (h : ℝ) - T - 2 * (q : ℝ), by ring, ?_, ?_⟩ <;>
    dsimp [d] at hq₁ hq₂ <;> linarith only [hq₁, hq₂]

/-- One can use a common length at least as large as any given input length. -/
theorem exists_rank78Comparator_length (m h : ℕ) (T : ℝ) :
    ∃ n : ℕ, m ≤ n ∧ h ≤ n ∧ 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h) := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((2 * (h : ℝ) - T) / 2)
  refine ⟨m + h + q, by omega, by omega, ?_⟩
  simp only [Nat.cast_add]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith only [hq, hm]

/-- Pad a finite input by zeros and place it in the same index type as the
comparator. -/
def rank78ZeroPad {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) (i : Fin n) : ℝ :=
  if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0

/-- Zero padding preserves all constraints used by the subset bound. -/
theorem rank78ZeroPad_spec {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ)
    (hlo : ∀ i, -2 ≤ x i) (hhi : ∀ i, x i ≤ 2) :
    (∀ i, -2 ≤ rank78ZeroPad hmn x i ∧ rank78ZeroPad hmn x i ≤ 2) ∧
      (∑ i, rank78ZeroPad hmn x i) = (∑ i, x i) ∧
      (∑ i, max 0 (rank78ZeroPad hmn x i)) = (∑ i, max 0 (x i)) := by
  have hm (i : Fin n) : i ∈ rank78Prefix hmn ↔ (i : ℕ) < m := by
    rw [rank78Prefix, mem_map]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      have he : (j : ℕ) = (i : ℕ) := congrArg Fin.val hj
      exact he ▸ j.isLt
    · intro hi
      exact ⟨⟨i, hi⟩, Fin.ext rfl⟩
  have hsum (g : ℝ → ℝ) (hg : g 0 = 0) :
      (∑ i, g (rank78ZeroPad hmn x i)) = ∑ i, g (x i) := by
    rw [← sum_subset (subset_univ (rank78Prefix hmn)) (show
      ∀ i ∈ (univ : Finset (Fin n)), i ∉ rank78Prefix hmn → g (rank78ZeroPad hmn x i) = 0 by
        intro i _ hi
        rw [rank78ZeroPad, dif_neg (fun h => hi ((hm i).2 h)), hg])]
    rw [rank78Prefix, sum_map]
    refine sum_congr rfl fun i _ => ?_
    have hi : ((Fin.castLEEmb hmn i : Fin n) : ℕ) < m := i.isLt
    rw [rank78ZeroPad, dif_pos hi] <;> rfl
  refine ⟨?_, hsum id rfl, hsum (max 0) (max_self 0)⟩
  intro i
  by_cases hi : (i : ℕ) < m
  · rw [rank78ZeroPad, dif_pos hi]
    exact ⟨hlo _, hhi _⟩
  · norm_num [rank78ZeroPad, hi]

/-- Finite weak majorization in subset form: each subset sum is bounded by
the equal-length initial segment of `y` (which is normally sorted). -/
def rank78WeakMajorized {n : ℕ} (x y : Fin n → ℝ) : Prop :=
  ∀ (s : Finset (Fin n)) (hs : s.card ≤ n),
    (∑ i ∈ s, x i) ≤ ∑ i ∈ rank78Prefix hs, y i

/-- The sharp comparator weakly majorizes each admissible vector. -/
theorem rank78WeakMajorized_comparator {n h : ℕ} {T : ℝ} {x : Fin n → ℝ}
    (hlo : ∀ i, -2 ≤ x i) (hhi : ∀ i, x i ≤ 2)
    (hpos : (∑ i, max 0 (x i)) ≤ 2 * (h : ℝ)) (htotal : (∑ i, x i) ≤ T)
    (hfit : 2 * (h : ℝ) - T ≤ 2 * ((n : ℝ) - h)) :
    rank78WeakMajorized x (rank78Comparator n h T) := by
  intro s hs
  rw [sum_rank78Comparator_prefix hfit]
  exact sum_subset_le_rank78PrefixBound hlo hhi hpos htotal s

end

end BFAbsolute.Rank78
