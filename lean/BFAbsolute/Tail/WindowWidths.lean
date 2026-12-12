import BFAbsolute.Tail.CellWindowMean

namespace BFAbsolute.Tail

/-- Number of windows when the maximum allowed length is 42. -/
def windowCount (s : ℕ) : ℕ := (s + 41) / 42

def windowWidths (s : ℕ) : List ℕ :=
  let b := windowCount s
  let d := s / b
  let r := s % b
  List.replicate r (d + 1) ++ List.replicate (b - r) d

def minWindowWidth (s₀ : ℕ) : ℕ := s₀ * 42 / (s₀ + 42)

private theorem windowCount_pos {s : ℕ} (hs : 0 < s) : 0 < windowCount s := by unfold windowCount; omega

/-- Balanced partition without dropping a final partial block. -/
theorem windowWidths_sum (s : ℕ) (hs : 0 < s) : (windowWidths s).sum = s := by
  let b := windowCount s
  let d := s / b
  let r := s % b
  have hr : r ≤ b := (Nat.mod_lt _ (windowCount_pos hs)).le
  have hd : b * d + r = s := Nat.div_add_mod _ _
  change (List.replicate r (d + 1) ++ List.replicate (b - r) d).sum = s
  simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have he : r + (b - r) = b := Nat.add_sub_of_le hr
  calc
    _ = (r + (b - r)) * d + r := by ring
    _ = _ := by rw [he, hd]

private theorem minWindowWidth_le_width (s₀ s : ℕ) (h₀ : s₀ ≤ s) (hs : 0 < s) :
    minWindowWidth s₀ ≤ s / windowCount s := by
  let w := minWindowWidth s₀
  let b := windowCount s
  have hw : w * (s₀ + 42) ≤ s₀ * 42 := Nat.div_mul_le_self _ _
  have hw42 : w ≤ 42 := by
    have h : s₀ * 42 < 43 * (s₀ + 42) := by omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < s₀ + 42)).mpr h)
  have hb : b * 42 ≤ s + 42 := by
    have ht := Nat.div_mul_le_self (s + 41) 42
    exact ht.trans (by omega)
  have h₀' : (s₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h₀
  have hw' : (w : ℝ) * ((s₀ : ℝ) + 42) ≤ (s₀ : ℝ) * 42 := by exact_mod_cast hw
  have hw42' : (w : ℝ) ≤ 42 := by exact_mod_cast hw42
  have hb' : (b : ℝ) * 42 ≤ (s : ℝ) + 42 := by exact_mod_cast hb
  have t := mul_nonneg (sub_nonneg.mpr hw42') (sub_nonneg.mpr h₀')
  have hbound : (w : ℝ) * (b : ℝ) ≤ (s : ℝ) := by
    nlinarith only [t, hw', mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg w)]
  exact (Nat.le_div_iff_mul_le (windowCount_pos hs)).mpr (by exact_mod_cast hbound)

/-- The uniform lower width at the minimum scale is sound for the balanced
partition at every larger suffix length. -/
theorem windowWidths_bounds (s₀ s : ℕ) (h₀ : s₀ ≤ s) (hs : 0 < s) (m : ℕ) (hm : m ∈ windowWidths s) :
    minWindowWidth s₀ ≤ m ∧ m ≤ 42 := by
  let b := windowCount s
  let d := s / b
  let r := s % b
  have hl : minWindowWidth s₀ ≤ d := minWindowWidth_le_width s₀ s h₀ hs
  have hb : s ≤ 42 * b := by
    unfold b windowCount
    exact BFAbsolute.Cert.le_mul_ceilDiv s 42 (by decide)
  have hdb : d * b ≤ s := Nat.div_mul_le_self _ _
  have hbb := windowCount_pos hs
  have hd : d ≤ 42 := Nat.le_of_mul_le_mul_right (hdb.trans hb) hbb
  change m ∈ List.replicate r (d + 1) ++ List.replicate (b - r) d at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨hr, he⟩ := List.mem_replicate.mp hm
    have hr' : 0 < r := Nat.pos_of_ne_zero hr
    have hde : d < 42 := by
      by_contra! h
      have hEq : d = 42 := le_antisymm hd h
      have hs' : b * d + r = s := Nat.div_add_mod _ _
      rw [hEq, Nat.mul_comm b 42] at hs'
      omega
    omega
  · have he := (List.mem_replicate.mp hm).2
    omega

namespace NearCell

open BFShared

variable {I : Instance} (e : NearCell I)

noncomputable def suffixLength149 : ℕ := ⌊suffixFraction e.band e.index e.regime * (149 : ℝ)⌋₊

theorem suffixLength149_le (hk : 149 ≤ opt I) : e.suffixLength149 ≤ e.suffixLength := by
  unfold suffixLength149 suffixLength
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hk)
    ((by norm_num : (0 : ℝ) ≤ 79 / 160).trans (suffixFraction_bounds e.band e.index e.regime).1))

theorem suffixLength149_ge : 73 ≤ e.suffixLength149 := by
  unfold suffixLength149
  apply Nat.le_floor
  change (73 : ℝ) ≤ suffixFraction e.band e.index e.regime * 149
  linarith only [(suffixFraction_bounds e.band e.index e.regime).1]

theorem minWindowWidth_pos : 0 < minWindowWidth e.suffixLength149 := by
  unfold minWindowWidth
  have h := e.suffixLength149_ge
  apply Nat.succ_le_iff.mp
  exact (Nat.le_div_iff_mul_le (by omega : 0 < e.suffixLength149 + 42)).mpr (by omega)

end NearCell

end BFAbsolute.Tail
