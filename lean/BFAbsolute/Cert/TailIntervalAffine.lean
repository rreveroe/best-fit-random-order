import BFAbsolute.Cert.TailIntervalMass

namespace BFAbsolute.Cert.TailIntervalMass

open BFAbsolute.Tail

/-- Work over the integers to allow a negative slope, then return to the
natural-number identity used by the interval transfer. -/
private theorem affine_of_int (f : Fin 1000 → ℕ) {l r i : Fin 1000}
    (hl : l ≤ i) (hr : i ≤ r) (c m : ℤ)
    (hf : ∀ x : Fin 1000, l ≤ x → x ≤ r → (f x : ℤ) = c + m * (x.val : ℤ)) :
    (r.val - l.val) * f i = (r.val - i.val) * f l + (i.val - l.val) * f r := by
  have hlr := hl.trans hr
  apply Int.ofNat_inj.mp
  change (((r.val - l.val) * f i : ℕ) : ℤ) =
    (((r.val - i.val) * f l + (i.val - l.val) * f r : ℕ) : ℤ)
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [Nat.cast_sub (show l.val ≤ r.val from hlr),
    Nat.cast_sub (show i.val ≤ r.val from hr), Nat.cast_sub (show l.val ≤ i.val from hl),
    hf i hl hr, hf l le_rfl hlr, hf r hlr le_rfl] <;> ring

private theorem profiles (b : DeficitBand) (l r : Fin 1000)
    (h : let q := 999 - 2 * b.ends.2
         r.val < q - 6 ∨ (q - 6 ≤ l.val ∧ r.val < q) ∨ q ≤ l.val) :
    ∃ t₀ t₁ g₀ g₁ : ℤ, ∀ x : Fin 1000, l ≤ x → x ≤ r →
      (tripleUnits b x : ℤ) = t₀ + t₁ * (x.val : ℤ) ∧
      ((tripleUnits b x * 149 - 1000 : ℕ) : ℤ) = g₀ + g₁ * (x.val : ℤ) := by
  let q := 999 - 2 * b.ends.2
  change r.val < q - 6 ∨ (q - 6 ≤ l.val ∧ r.val < q) ∨ q ≤ l.val at h
  have hq (x : Fin 1000) : tripleUnits b x = q - x.val := by
    dsimp only [q, tripleUnits]
    omega
  have ht (x : Fin 1000) (hx : x.val < q) :
      (tripleUnits b x : ℤ) = (q : ℤ) - (x.val : ℤ) := by
    rw [hq, Nat.cast_sub hx.le]
  rcases h with hlow | ⟨hleft, hright⟩ | hhigh
  · refine ⟨(q : ℤ), -1, (q : ℤ) * 149 - 1000, -149, ?_⟩
    intro x _ hx
    have hxr : x.val ≤ r.val := hx
    have hcut : x.val < q := by omega
    have hg : 1000 ≤ tripleUnits b x * 149 := by
      rw [hq]
      omega
    constructor
    · rw [ht x hcut] <;> ring
    · rw [Nat.cast_sub hg, Nat.cast_mul, ht x hcut] <;> ring
  · refine ⟨(q : ℤ), -1, 0, 0, ?_⟩
    intro x hx hy
    have hxl : l.val ≤ x.val := hx
    have hxr : x.val ≤ r.val := hy
    have hcut : x.val < q := by omega
    have hg : tripleUnits b x * 149 ≤ 1000 := by
      rw [hq]
      omega
    constructor
    · rw [ht x hcut] <;> ring
    · simp [Nat.sub_eq_zero_of_le hg]
  · refine ⟨0, 0, 0, 0, ?_⟩
    intro x hx _
    have hz : tripleUnits b x = 0 := by
      rw [hq]
      exact Nat.sub_eq_zero_of_le (hhigh.trans (show l.val ≤ x.val from hx))
    simp [hz]

private theorem nonneutral_profile {b : DeficitBand} {l r : Fin 1000}
    {t₀ t₁ g₀ g₁ : ℤ}
    (ht : ∀ x : Fin 1000, l ≤ x → x ≤ r →
      (tripleUnits b x : ℤ) = t₀ + t₁ * (x.val : ℤ) ∧
      ((tripleUnits b x * 149 - 1000 : ℕ) : ℤ) = g₀ + g₁ * (x.val : ℤ))
    (a : Fin 6) : ∃ c m : ℤ, ∀ x : Fin 1000, l ≤ x → x ≤ r →
      (nonneutralWeight b x a : ℤ) = c + m * (x.val : ℤ) := by
  fin_cases a
  · refine ⟨5 * t₀ * 149, 5 * t₁ * 149, ?_⟩
    intro x hx hy
    change ((5 * (tripleUnits b x * 149) : ℕ) : ℤ) = _
    simp only [Nat.cast_mul, Nat.cast_ofNat, (ht x hx hy).1]
    ring
  · refine ⟨5 * g₀, 5 * g₁, ?_⟩
    intro x hx hy
    change ((5 * (tripleUnits b x * 149 - 1000) : ℕ) : ℤ) = _
    simp only [Nat.cast_mul, Nat.cast_ofNat, (ht x hx hy).2]
    ring
  · refine ⟨5 * t₀ * 149, 5 * t₁ * 149, ?_⟩
    intro x hx hy
    change ((5 * (tripleUnits b x * 149) : ℕ) : ℤ) = _
    simp only [Nat.cast_mul, Nat.cast_ofNat, (ht x hx hy).1]
    ring
  · refine ⟨0, 4 * 149, ?_⟩
    intro x _ _
    change ((4 * x.val * 149 : ℕ) : ℤ) = _
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  · refine ⟨0, 6 * 149, ?_⟩
    intro x _ _
    change ((6 * x.val * 149 : ℕ) : ℤ) = _
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring
  · refine ⟨0, 0, ?_⟩
    intro x _ _
    change ((0 : ℕ) : ℤ) = _
    simp

/-- Inclusive endpoints in one of the actual half-open weight branches
`[0,q-6)`, `[q-6,q)`, `[q,1000)`, for any deficit band. -/
theorem affineBetween_of_branches (b : DeficitBand) (l r : Fin 1000)
    (h : let q := 999 - 2 * b.ends.2
         r.val < q - 6 ∨ (q - 6 ≤ l.val ∧ r.val < q) ∨ q ≤ l.val) :
    AffineBetween b l r := by
  obtain ⟨t₀, t₁, g₀, g₁, ht⟩ := profiles b l r h
  have hd (i : Fin 1000) (hl : l ≤ i) (hr : i ≤ r) :
      (r.val - l.val) * roleDen149 i =
        (r.val - i.val) * roleDen149 l + (i.val - l.val) * roleDen149 r := by
    apply affine_of_int roleDen149 hl hr (10 * 149 * 3000) (-(10 * 149))
    intro x _ _
    have hx : x.val ≤ 3000 := x.isLt.le.trans (by decide)
    simp only [roleDen149, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hx]
    ring
  refine ⟨?_, hd⟩
  intro i hl hr a
  have hw (j : Fin 6) (hj : j ≠ 5) :
      (r.val - l.val) * roleWeights149 b i j =
        (r.val - i.val) * roleWeights149 b l j + (i.val - l.val) * roleWeights149 b r j := by
    obtain ⟨c, m, hf⟩ := nonneutral_profile ht j
    simp only [roleWeights149, if_neg hj]
    exact affine_of_int (fun x => nonneutralWeight b x j) hl hr c m hf
  by_cases ha : a = 5
  · subst a
    have htotal (x : Fin 1000) := roleWeights149_sum b x
    simp only [Fin.sum_univ_six] at htotal
    have hi := congrArg (fun n => (r.val - l.val) * n) (htotal i)
    have hL := congrArg (fun n => (r.val - i.val) * n) (htotal l)
    have hR := congrArg (fun n => (i.val - l.val) * n) (htotal r)
    simp only [Nat.mul_add] at hi hL hR
    have h0 := hw 0 (by decide)
    have h1 := hw 1 (by decide)
    have h2 := hw 2 (by decide)
    have h3 := hw 3 (by decide)
    have h4 := hw 4 (by decide)
    have hD := hd i hl hr
    omega
  · exact hw a ha

end BFAbsolute.Cert.TailIntervalMass
