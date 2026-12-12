import BFAbsolute.Rank78.ProductCompare

/-! Rank-sensitive fixed-tick comparison for the strict last gate. -/

namespace BFAbsolute.Rank78

open scoped BigOperators

noncomputable section

/-- The comparison sample has one independent prefix draw for the pivot, and
separate prefix and window draws for every other label. -/
abbrev PivotGateSample (n m : ℕ) := Fin m × (Fin n → Fin m × Fin m)

/-- Actual gate difference at the pivot's fixed tick. The offset includes any
fixed fee and the negative of the strict gate threshold. -/
def pivotGateActual {n m : ℕ} (j : Fin m) (a : Fin (n + 1) → ℕ)
    (w : Fin (n + 1) → ℝ) (z : ℝ) (s : Fin (n + 1) → Fin m) : ℝ :=
  z + ∑ i, clockNestedIncrement (a i) (j.val + 1) (w i) 3 (s i)

/-- Comparison gate difference. Only the pivot uses the mode-specific upper
bound `u`; `c` governs the nonpivot window contributions individually. -/
def pivotGateIndependent {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (a : Fin (n + 1) → ℕ) (w c : Fin (n + 1) → ℝ) (z u : ℝ) (s : PivotGateSample n m) : ℝ :=
  let q := j.val + 1
  let t := (q : ℝ) / m
  z + (∑ i, clockIndependentIncrement (a (pivot.succAbove i)) q
    (w (pivot.succAbove i)) (c (pivot.succAbove i)) (s.2 i)) +
    (if s.1.val < q then w pivot else 0) + 3 + (1 - t) * u

/-- Requirements apply only to active windows, and never impose the
nonpivot weight bound on the pivot. Empty windows need no bound on either
weight or coefficient. The value `c pivot` is unused. -/
structure PivotGatePolicy {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (a : Fin (n + 1) → ℕ) (w c : Fin (n + 1) → ℝ) (u : ℝ) : Prop where
  pivot_active : a pivot ≤ j.val
  pivot_weight : w pivot ≤ u
  active_weight : ∀ i, i ≠ pivot → a i ≤ j.val → w i ≤ 1
  nonpos_coeff : ∀ i, i ≠ pivot → a i ≤ j.val → w i ≤ 0 → 3 ≤ c i
  pos_coeff : ∀ i, i ≠ pivot → a i ≤ j.val → 0 < w i → 4 - ((j.val + 1 : ℕ) : ℝ) / m ≤ c i

/-- Earlier windows guaranteed to have nonpositive weight retain `3`.
Outside that set the comparison uses the inflated coefficient, regardless
of sign. Taking `early = ∅` covers the mode with no sign simplification. -/
def pivotGateRankCoeff {n m : ℕ} (j : Fin m) (early : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) : ℝ :=
  if i ∈ early then 3 else 4 - ((j.val + 1 : ℕ) : ℝ) / m

private theorem pivotGate_mass_bounds {m : ℕ} (j : Fin m) :
    0 ≤ ((j.val + 1 : ℕ) : ℝ) / m ∧ ((j.val + 1 : ℕ) : ℝ) / m ≤ 1 := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : j.val + 1 ≤ m := j.isLt
  have hq' : ((j.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hq
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm'.le,
    (div_le_iff₀ hm').2 (by simpa only [one_mul] using hq')⟩

theorem PivotGatePolicy.of_early {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (a : Fin (n + 1) → ℕ) (w : Fin (n + 1) → ℝ) (u : ℝ)
    (early : Finset (Fin (n + 1))) (ha : a pivot ≤ j.val) (hp : w pivot ≤ u)
    (hw : ∀ i, i ≠ pivot → a i ≤ j.val → w i ≤ 1)
    (he : ∀ i, i ≠ pivot → a i ≤ j.val → i ∈ early → w i ≤ 0) :
    PivotGatePolicy pivot j a w (pivotGateRankCoeff j early) u := by
  refine ⟨ha, hp, hw, ?_, ?_⟩
  · intro i _ _ _
    by_cases hi : i ∈ early
    · simp [pivotGateRankCoeff, hi]
    · have ht := (pivotGate_mass_bounds j).2
      simp only [pivotGateRankCoeff, if_neg hi]
      linarith only [ht]
  · intro i hip hai hwi
    have hi : i ∉ early := fun h => (not_lt_of_ge (he i hip hai h)) hwi
    simp [pivotGateRankCoeff, hi]

/-- The pivot has a deterministic actual contribution. Its independent
replacement uses the exact prefix marginal and Jensen with the mode upper
bound; the comparison does not require that bound to be nonnegative. -/
theorem finiteMean_clockSelf_le {m q : ℕ} (hm : 0 < m) (hq : q ≤ m)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (z : ℝ) {w u : ℝ} (hw : w ≤ u) :
    f (z + w + 3) ≤ finiteMean (fun k : Fin m =>
      f (z + (if k.val < q then w else 0) + 3 + (1 - (q : ℝ) / m) * u)) := by
  let t : ℝ := (q : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (q : ℝ) ≤ m := by exact_mod_cast hq
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hm'.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hm').2 (by simpa only [one_mul] using hq')
  calc
    _ ≤ (1 - t) * f (z + 3 + (1 - t) * u) + t * f (z + w + 3 + (1 - t) * u) :=
      self_le_independent hf hmono z hw ht0 ht1
    _ = finiteMean (fun k : Fin m =>
        if k.val < q then f (z + w + 3 + (1 - t) * u) else f (z + 3 + (1 - t) * u)) :=
      (finiteMean_clockPrefix_ite hm hq _ _).symm
    _ = _ := by
      apply congrArg finiteMean
      funext k
      by_cases hk : k.val < q <;> simp [hk, t]

/-- Fixing only the specified label's tick, replace the nonpivot coordinates
one by one, then apply the self comparison at every value of the independent
other-coordinate sum. There is no conditioning on the outcome of the gate. -/
theorem clockPivotFiber_mean_le_policy {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (a : Fin (n + 1) → ℕ) (w c : Fin (n + 1) → ℝ) (z u : ℝ)
    (policy : PivotGatePolicy pivot j a w c u) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    finiteMean (fun x : {x : ClockSample (n + 1) m // x.1 pivot = j} =>
      f (pivotGateActual j a w z x.val.1)) ≤
    finiteMean (fun s => f (pivotGateIndependent pivot j a w c z u s)) := by
  classical
  let q := j.val + 1
  have hq : q ≤ m := j.isLt
  have hjq : j.val < q := Nat.lt_succ_self _
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  let a' (i : Fin n) := a (pivot.succAbove i)
  let w' (i : Fin n) := w (pivot.succAbove i)
  let c' (i : Fin n) := c (pivot.succAbove i)
  let rest (s : Fin n → Fin m × Fin m) := ∑ i,
    clockIndependentIncrement (a' i) q (w' i) (c' i) (s i)
  have hw' (i : Fin n) (hi : a' i < q) : w' i ≤ 1 :=
    policy.active_weight _ (pivot.succAbove_ne i) (Nat.lt_succ_iff.mp hi)
  have hc' (i : Fin n) (hi : a' i < q) :
      (if w' i ≤ 0 then 3 else 4 - (q : ℝ) / m) ≤ c' i := by
    have hne := pivot.succAbove_ne i
    have hai : a (pivot.succAbove i) ≤ j.val := Nat.lt_succ_iff.mp hi
    by_cases hwi : w' i ≤ 0
    · rw [if_pos hwi]
      exact policy.nonpos_coeff _ hne hai hwi
    · rw [if_neg hwi]
      exact policy.pos_coeff _ hne hai (lt_of_not_ge hwi)
  calc
    _ = finiteMean (fun s : Fin n → Fin m =>
        f ((z + w pivot + 3) + ∑ i, clockNestedIncrement (a' i) q (w' i) 3 (s i))) := by
      rw [clockPivotFiber_mean pivot j (fun x => f (pivotGateActual j a w z x))]
      apply congrArg finiteMean
      funext s
      unfold pivotGateActual
      rw [Fin.sum_univ_succAbove _ pivot]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      change f (z + (clockNestedIncrement (a pivot) q (w pivot) 3 j +
        ∑ i, clockNestedIncrement (a' i) q (w' i) 3 (s i))) = _
      have hself : clockNestedIncrement (a pivot) q (w pivot) 3 j = w pivot + 3 := by
        simp [clockNestedIncrement, policy.pivot_active, hjq]
      rw [hself]
      simp only [add_assoc]
    _ ≤ finiteMean (fun s : Fin n → Fin m × Fin m => f ((z + w pivot + 3) + rest s)) :=
      finiteMean_clockProduct_le hm hq a' w' c' hf hmono (z + w pivot + 3) hw' hc'
    _ ≤ _ := by
      rw [finiteMean_prod_right]
      apply finiteMean_mono
      intro s
      change f ((z + w pivot + 3) + rest s) ≤ finiteMean (fun k : Fin m =>
        f (z + rest s + (if k.val < q then w pivot else 0) + 3 + (1 - (q : ℝ) / m) * u))
      have hz : (z + w pivot + 3) + rest s = (z + rest s) + w pivot + 3 := by ring
      rw [hz]
      exact finiteMean_clockSelf_le hm hq hf hmono (z + rest s) policy.pivot_weight

/-- The positive hinge of the positively scaled gate difference. For range
transfer, `scale` is the ratio of reference to actual size. -/
def pivotGateHinge (scale margin x : ℝ) : ℝ := max 0 (scale * x + margin) / margin

theorem pivotGateHinge_convex {scale margin : ℝ} (hs : 0 ≤ scale) (hd : 0 < margin) :
    ConvexOn ℝ Set.univ (pivotGateHinge scale margin) := by
  have hi : ConvexOn ℝ (Set.univ : Set ℝ) (id : ℝ → ℝ) := convexOn_id convex_univ
  have ha : ConvexOn ℝ Set.univ (fun x : ℝ => scale * x + margin) := by
    simpa only [Pi.add_apply, smul_eq_mul, id] using (hi.smul hs).add_const margin
  have h0 : ConvexOn ℝ Set.univ (fun _ : ℝ => (0 : ℝ)) := convexOn_const 0 convex_univ
  have hmax : ConvexOn ℝ Set.univ (fun x : ℝ => max 0 (scale * x + margin)) := by
    exact h0.sup ha
  have hh := hmax.smul (inv_nonneg.mpr hd.le)
  have he : (fun x : ℝ => margin⁻¹ • max 0 (scale * x + margin)) = pivotGateHinge scale margin := by
    funext x
    change margin⁻¹ * max 0 (scale * x + margin) = max 0 (scale * x + margin) / margin
    rw [div_eq_mul_inv, mul_comm]
  rw [he] at hh
  exact hh

theorem pivotGateHinge_monotone {scale margin : ℝ} (hs : 0 ≤ scale) (hd : 0 < margin) :
    Monotone (pivotGateHinge scale margin) := by
  intro x y hxy
  exact div_le_div_of_nonneg_right
    (max_le_max le_rfl (add_le_add_right (mul_le_mul_of_nonneg_left hxy hs) margin)) hd.le

/-- Scaling by a positive reference-to-actual ratio preserves the failure
indicator. Compare only its convex hinge majorant on the unrestricted fiber. -/
theorem clockPivotFiber_failure_le_hinge {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (a : Fin (n + 1) → ℕ) (w c : Fin (n + 1) → ℝ) (z u : ℝ)
    (policy : PivotGatePolicy pivot j a w c u) {scale margin : ℝ} (hs : 0 < scale)
    (hd : 0 < margin) :
    finiteMean (fun x : {x : ClockSample (n + 1) m // x.1 pivot = j} =>
      if 0 ≤ pivotGateActual j a w z x.val.1 then (1 : ℝ) else 0) ≤
    finiteMean (fun s => pivotGateHinge scale margin (pivotGateIndependent pivot j a w c z u s)) := by
  calc
    _ ≤ finiteMean (fun x : {x : ClockSample (n + 1) m // x.1 pivot = j} =>
        pivotGateHinge scale margin (pivotGateActual j a w z x.val.1)) := by
      apply finiteMean_mono
      intro x
      simpa only [pivotGateHinge, mul_nonneg_iff_of_pos_left hs] using
        (failure_le_hinge (x := scale * pivotGateActual j a w z x.val.1) hd)
    _ ≤ _ := clockPivotFiber_mean_le_policy pivot j a w c z u policy
      (pivotGateHinge_convex hs.le hd) (pivotGateHinge_monotone hs.le hd)

end

end BFAbsolute.Rank78
