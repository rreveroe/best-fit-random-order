import BFAbsolute.Cert.TailIntervalMass

namespace BFAbsolute.Cert.TailIntervalBlocks

open BFAbsolute.Tail CellArithmetic TailIntervalMass

/-- Index the half-open density block `[lo, lo + len)`. -/
def blockIndex (lo len : ℕ) (h : lo + len ≤ 1000) (j : Fin len) : Fin 1000 :=
  ⟨lo + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt lo) h⟩

@[simp] theorem blockIndex_val (lo len : ℕ) (h : lo + len ≤ 1000) (j : Fin len) :
    (blockIndex lo len h j).val = lo + j.val := rfl

/-- The geometry checks for candidates indexed locally within a block. -/
def BlockGeometry (b : DeficitBand) (lo len : ℕ) (h : lo + len ≤ 1000)
    (c : Fin len → Candidate) : Prop :=
  ∀ j : Fin len, GeometryOK b (blockIndex lo len h j) .r3 (c j)

instance (b : DeficitBand) (lo len : ℕ) (h : lo + len ≤ 1000)
    (c : Fin len → Candidate) : Decidable (BlockGeometry b lo len h c) := by
  unfold BlockGeometry
  infer_instance

/-- Check every applicable window against the supplied initial column `U`.
The decision procedure only uses that column, not the DP or its certificate.
Generated callers can check geometry and windows separately in groups of 16–32 rows. -/
def BlockWindows (b : DeficitBand) (lo len : ℕ) (h : lo + len ≤ 1000)
    (c : Fin len → Candidate) (U : ℕ → ℕ) : Prop :=
  ∀ (j : Fin len) (m : Fin 43),
    minWindowWidth (sQ b (blockIndex lo len h j) .r3) ≤ m.val →
      WindowOK (nQ b (blockIndex lo len h j)) m.val (U m.val) (c j).rate

instance (b : DeficitBand) (lo len : ℕ) (h : lo + len ≤ 1000)
    (c : Fin len → Candidate) (U : ℕ → ℕ) : Decidable (BlockWindows b lo len h c U) := by
  unfold BlockWindows
  infer_instance

/-- Certified rows, expressed with global indices so proofs for neighboring
blocks can be assembled even if they used different interval tables. -/
abbrev BlockRows (b : DeficitBand) (lo len : ℕ) : Prop :=
  ∀ i : Fin 1000, lo ≤ i.val → i.val < lo + len → ∃ c, RowOK b i .r3 c

/-- A closed certified interval `[l, r]` covers the block. Only after the
cheap checks have been proved do we relate `U` to the full table `H`. -/
theorem rows_r3_of_interval_block {b : DeficitBand} {l r : Fin 1000}
    {H : ℕ → Fin 72 → ℕ} {lo len : ℕ} (h : lo + len ≤ 1000)
    {c : Fin len → Candidate} {U : ℕ → ℕ}
    (hTable : UpperTable table3 b l r scale 42 H)
    (hLeft : l.val ≤ lo) (hRight : lo + len ≤ r.val + 1)
    (hInitial : ∀ m : Fin 43, U m.val = H m.val table3.initial)
    (hg : BlockGeometry b lo len h c) (hw : BlockWindows b lo len h c U) :
    BlockRows b lo len := by
  intro i hlo hhi
  let j : Fin len := ⟨i.val - lo, by omega⟩
  have hidx : blockIndex lo len h j = i := by
    apply Fin.ext
    change lo + (i.val - lo) = i.val
    omega
  have hl : l ≤ i := by
    change l.val ≤ i.val
    exact hLeft.trans hlo
  have hr : i ≤ r := by
    change i.val ≤ r.val
    omega
  refine ⟨c j, row_r3_of_interval_table hTable hl hr ?_ ?_⟩
  · simpa only [hidx] using hg j
  · intro m hm
    have hm' : minWindowWidth (sQ b (blockIndex lo len h j) .r3) ≤ m.val := by
      simpa only [hidx] using hm
    simpa only [hidx, hInitial m] using hw j m hm'

/-- Glue adjacent half-open blocks; no numerical fields are rechecked. -/
theorem BlockRows.append {b : DeficitBand} {lo len₁ len₂ : ℕ}
    (h₁ : BlockRows b lo len₁) (h₂ : BlockRows b (lo + len₁) len₂) :
    BlockRows b lo (len₁ + len₂) := by
  intro i hlo hhi
  by_cases hmid : i.val < lo + len₁
  · exact h₁ i hlo hmid
  · exact h₂ i (by omega) (by omega)

end BFAbsolute.Cert.TailIntervalBlocks
