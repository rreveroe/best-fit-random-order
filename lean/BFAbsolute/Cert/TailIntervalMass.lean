import BFAbsolute.Cert.TailMassTransfer

namespace BFAbsolute.Cert.TailIntervalMass

open BFAbsolute.Tail CellArithmetic

private theorem ceilDiv_le_of_num_le {x d U : ℕ} (hd : 0 < d) (h : x ≤ d * U) :
    ceilDiv x d ≤ U := by
  unfold ceilDiv
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  rw [Nat.succ_mul]
  rw [Nat.mul_comm d U] at h
  omega

/-- The raw numerator dot product with fixed successor coefficients. Keeping
weights and denominator at the *same* density is essential. -/
def dot (b : DeficitBand) (i : Fin 1000) (q : Fin 6 → ℕ) : ℕ :=
  ∑ a, roleWeights149 b i a * q a

/-- Closed endpoints are useful inside the recurrence; a public half-open
integer interval `[l,u)` uses `u-1` as the right endpoint. -/
structure AffineBetween (b : DeficitBand) (l r : Fin 1000) : Prop where
  weight : ∀ i : Fin 1000, l ≤ i → i ≤ r → ∀ a,
    (r.val - l.val) * roleWeights149 b i a =
      (r.val - i.val) * roleWeights149 b l a + (i.val - l.val) * roleWeights149 b r a
  denominator : ∀ i : Fin 1000, l ≤ i → i ≤ r →
    (r.val - l.val) * roleDen149 i =
      (r.val - i.val) * roleDen149 l + (i.val - l.val) * roleDen149 r

/-- Two endpoint checks imply the cleared-denominator check throughout an
affine segment. The singleton case needs only its own endpoint. -/
theorem dot_le_of_endpoints {b : DeficitBand} {l r i : Fin 1000}
    (hA : AffineBetween b l r) (hl : l ≤ i) (hr : i ≤ r)
    (q : Fin 6 → ℕ) (U : ℕ)
    (hL : dot b l q ≤ 6 * roleDen149 l * U)
    (hR : dot b r q ≤ 6 * roleDen149 r * U) : dot b i q ≤ 6 * roleDen149 i * U := by
  by_cases he : l = r
  · subst r
    simpa [le_antisymm hr hl] using hL
  let d := r.val - l.val
  let L := r.val - i.val
  let R := i.val - l.val
  have hlt : l < r := lt_of_le_of_ne (hl.trans hr) he
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hdot : d * dot b i q = L * dot b l q + R * dot b r q := by
    unfold dot
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    calc
      d * (roleWeights149 b i a * q a) = (d * roleWeights149 b i a) * q a := by rw [Nat.mul_assoc]
      _ = L * (roleWeights149 b l a * q a) + R * (roleWeights149 b r a * q a) := by
        rw [show d * roleWeights149 b i a = _ from hA.weight i hl hr a, Nat.add_mul]
        simp only [L, R, Nat.mul_assoc]
  have hden : d * (6 * roleDen149 i * U) = L * (6 * roleDen149 l * U) + R * (6 * roleDen149 r * U) := by
    calc
      d * (6 * roleDen149 i * U) = (d * roleDen149 i) * (6 * U) := by ac_rfl
      _ = L * (6 * roleDen149 l * U) + R * (6 * roleDen149 r * U) := by
        rw [show d * roleDen149 i = _ from hA.denominator i hl hr, Nat.add_mul]
        dsimp only [L, R]
        ac_rfl
  apply (Nat.mul_le_mul_left_iff hd).mp
  rw [hdot, hden]
  exact Nat.add_le_add (Nat.mul_le_mul_left L hL) (Nat.mul_le_mul_left R hR)

/-- Fixed row coefficients constructed from a single previous bound layer. -/
def rowQ {n : ℕ} (T : WindowTable n) (H : ℕ → Fin n → ℕ) (j : ℕ) (s : Fin n) (a : Fin 6) : ℕ :=
  hitNumerator (T.next s a).2 * H j (T.next s a).1

/-- A single table for the interval, with its verifier checking only the two
endpoints at every state and depth. These are proof fields, not trusted bits. -/
structure UpperTable {n : ℕ} (T : WindowTable n) (b : DeficitBand) (l r : Fin 1000)
    (D depth : ℕ) (H : ℕ → Fin n → ℕ) : Prop where
  affine : AffineBetween b l r
  zero : ∀ s, D ≤ H 0 s
  next : ∀ j < depth, ∀ s,
    dot b l (rowQ T H j s) ≤ 6 * roleDen149 l * H (j+1) s ∧
    dot b r (rowQ T H j s) ≤ 6 * roleDen149 r * H (j+1) s

private theorem vector_get_ofFn {n : ℕ} (f : Fin n → ℕ) (s : Fin n) :
    (Vector.ofFn f).get s = f s := by
  change (Vector.ofFn f)[s.val] = _
  exact Vector.getElem_ofFn s.isLt

/-- The certificate bounds the actual finite-state recurrence at every step,
not just the unrounded linear operator or the final real transform. -/
theorem UpperTable.sound {n : ℕ} {T : WindowTable n} {b : DeficitBand} {l r : Fin 1000}
    {D depth : ℕ} {H : ℕ → Fin n → ℕ} (h : UpperTable T b l r D depth H)
    {i : Fin 1000} (hl : l ≤ i) (hr : i ≤ r) {m : ℕ} (hm : m ≤ depth) (s : Fin n) :
    (windowVector T (roleWeights149 b i) (roleDen149 i) D m).get s ≤ H m s := by
  induction m generalizing s with
  | zero => simpa [windowVector, Vector.get] using h.zero s
  | succ m ih =>
    have hm' : m < depth := Nat.lt_of_succ_le hm
    obtain ⟨hL, hR⟩ := h.next m hm' s
    have hw := dot_le_of_endpoints h.affine hl hr _ _ hL hR
    rw [windowVector, vector_get_ofFn]
    apply ceilDiv_le_of_num_le (Nat.mul_pos (by decide) (roleDen149_pos i))
    refine le_trans ?_ hw
    unfold dot rowQ
    apply Finset.sum_le_sum
    intro a _
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih hm'.le (T.next s a).1)

/-- Reuse the one interval DP table in each numerical row. Cheap geometry
and rate tests may still depend on the density. No old r3 row is imported. -/
theorem row_r3_of_interval_table {b : DeficitBand} {l r i : Fin 1000}
    {H : ℕ → Fin 72 → ℕ} (h : UpperTable table3 b l r scale 42 H)
    (hl : l ≤ i) (hr : i ≤ r) {c : Candidate} (hg : GeometryOK b i .r3 c)
    (hw : ∀ m : Fin 43, minWindowWidth (sQ b i .r3) ≤ m.val →
      WindowOK (nQ b i) m.val (H m.val table3.initial) c.rate) : RowOK b i .r3 c := by
  refine ⟨hg, ?_⟩
  intro m hm
  apply WindowOK.of_mass_le (hw m hm) (mass_pos b i .r3 m.val)
  change (windowVector table3 (roleWeights149 b i) (roleDen149 i) scale m.val).get table3.initial ≤ _
  exact h.sound hl hr (Nat.le_of_lt_succ m.isLt) _

end BFAbsolute.Cert.TailIntervalMass
