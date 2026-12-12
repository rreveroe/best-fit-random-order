import BFAsymptotic.NodeBoundaryCache
import BFAsymptotic.NodeStockEncoding

namespace BFAsymptotic.ExactNode
open TierKey

/-- Validate the expensive constants once per layer count and horizon.
The hints are exact integers, not replacement values for the recurrence. -/
structure ClockMemo where
  divisor : ℕ
  geom : ℕ

def ClockMemo.Valid (m : ClockMemo) (k H : ℕ) : Prop :=
  m.divisor = nodeRadix^(H+1) ∧ m.geom = PackedClock.pack nodeRadix H (fun h => (23*k)^h)

def fastPackedOK (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (m : ClockMemo) (j : Fin (r+1)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let rhs := if stopNode 3 (g.stock j) then
      PackedClock.pack nodeRadix (H+1) (fun h => (23*k)^h*(T.terminal j+nodeDebit*h))
    else T.terminal j+nodeRadix*(T.reward j*m.geom+
      ((T.links g j).map (fun (w,t) => w*T.code t)).sum)
  decide (T.code j % m.divisor = rhs % m.divisor)

theorem fast_packed_sound (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (m : ClockMemo) (hm : m.Valid k H)
    (j : Fin (r+1)) (h : fastPackedOK r k row H m j = true) :
    (codeTable r k row).packedOK (codeGraph r k row) 3 H j = true := by
  obtain ⟨h₀,h₁⟩ := hm
  unfold fastPackedOK at h
  unfold PackedTable.packedOK PackedClock.rhs
  simpa only [h₀,h₁] using h

/-- Check the already computed successor by its numeral. Its decoder is
proved to return the very same ordered keys, not just some acceptable
permutation or some stock with the same fingerprint. -/
def fastStepOK (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1)) (a : Fin (4+2*k)) : Bool :=
  let out := eval (codeType k a) s.1
  let dst := (sealStock 3 (canonical out.1,true)).1
  let t := (codeGraph r k row).jump j a
  decide (dst.length ≤ 24 ∧ t.val ≠ 0 ∧ (row t.val).stock = packTierStock dst ∧ (codeTable r k row).openings j a = out.2)

theorem fast_step_sound (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1)) (a : Fin (4+2*k))
    (hs : ∀ b ∈ s.1, keyEncodable b) (h : fastStepOK r k row s j a = true) : rowStepOK r k row s j a = true := by
  let out := eval (codeType k a) s.1
  let s' := sealStock 3 (canonical out.1,true)
  let t := (codeGraph r k row).jump j a
  have hh : s'.1.length ≤ 24 ∧ t.val ≠ 0 ∧ (row t.val).stock = packTierStock s'.1 ∧
      (codeTable r k row).openings j a = out.2 := of_decide_eq_true h
  obtain ⟨hlen,hpos,he,hopen⟩ := hh
  have hv := sealed_encodable 3 (canonical out.1,true) (canonical_encodable _ (eval_encodable _ _ hs))
  have hpack := unpack_pack_stock s'.1 24 hlen hv
  have hflag : s'.2 = true := by dsimp [s',sealStock]; split <;> rfl
  have ht : (codeGraph r k row).stock t = s' := by
    apply Prod.ext
    · change unpackTierStock 24 (row t.val).stock = s'.1
      rw [he,hpack]
    · change decide (t.val ≠ 0) = s'.2
      rw [decide_eq_true hpos,hflag]
  exact decide_eq_true ⟨ht,hopen⟩

def rowFastOK (C : BoundaryCache) (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ)
    (m : ClockMemo) (j : Fin (r+1)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  (cachedBoundaryOK C (hint j.val) s (T.terminal j) &&
    (stopNode 3 s || (List.finRange (4+2*k)).all (fastStepOK r k row s j))) && fastPackedOK r k row H m j

/-- All semantically significant checks are inherited by the original
checker, so the existing exact-node theorem and fixed settlement apply. -/
theorem row_fast_sound (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (m : ClockMemo) (hm : m.Valid k H) (j : Fin (r+1))
    (h : rowFastOK C hint r k row H m j = true) : rowPackedOK r k row H j = true := by
  apply row_cached_sound C hc hint r k row H j
  obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hA
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₁,?_⟩,
    fast_packed_sound r k row H m hm j hB⟩
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp h₂ with hstop | hjump
  · exact Or.inl hstop
  · refine Or.inr (List.all_eq_true.mpr fun a ha => ?_)
    exact fast_step_sound r k row ((codeGraph r k row).stock j) j a
      (decoder_stock_encodable 24 (row j.val).stock) (List.all_eq_true.mp hjump a ha)

end BFAsymptotic.ExactNode
