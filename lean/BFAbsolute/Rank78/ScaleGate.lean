import BFAbsolute.Rank78.FeeSupport

namespace BFAbsolute.Rank78

noncomputable section

/-- The inflated independent self contribution belongs in the fixed shift.
The ordinary group has coefficient 3 and the other group 4-t. -/
def gateShift (mode : FeeMode) (d : ℕ) (t v w : ℝ) : ℝ :=
  (match mode with
    | .small => (4/3 : ℝ)
    | .middle => 2
    | .large => 4) - 4 + 3*d + 3 + (1-t)*selfAllowance mode + 3*v + (4-t)*w

theorem gateShift_nonneg (mode : FeeMode) (d : ℕ) {t v w : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w) : 0 ≤ gateShift mode d t v w := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hwm := mul_nonneg (by linarith only [ht.2] : (0:ℝ) ≤ 4-t) hw
  cases mode <;> simp only [gateShift,selfAllowance] <;> nlinarith only [hd,ht.1,ht',hv,hwm]

/-- Monotonicity of normalized fees at fixed pivot rank and original deficit.
This proves the exact direction used after scaling, with no `k/h` loss in
one-label gate failure. -/
theorem scaled_feeAllowance_le (mode : FeeMode) {h k j d : ℕ} (hpos : 0 < h) (hk : h ≤ k) :
    ((h : ℝ)/k) * feeAllowance mode k j d ≤ feeAllowance mode h j d := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos.trans_le hk
  have hhk : (h : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hswap (a b : ℝ) : (a/b) * feeAllowance mode k j d = (a * feeAllowance mode k j d)/b := by ring
  rw [hswap]
  apply (div_le_iff₀ hkpos).2
  have hJ := mul_le_mul_of_nonneg_right hhk hj
  have hD := mul_le_mul_of_nonneg_right hhk hd
  cases mode <;> simp only [feeAllowance] <;> nlinarith only [hJ,hD]

/-- Taking a positive scale before hinge comparison preserves the failure
inequality, including equality. It does not compare tail probabilities by
an application of Jensen. -/
theorem scaled_shift_le_shift {h k : ℕ} (hpos : 0 < h) (hk : h ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    ((h : ℝ)/k) * C ≤ C := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hpos.trans_le hk
  have hl : (h : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ((div_le_one hkpos).mpr hl) hC

end

end BFAbsolute.Rank78
