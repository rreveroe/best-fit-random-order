import BFAsymptotic.PackedNodeCheck

namespace BFAsymptotic.ExactNode
open TierKey Bellman

/-- Cache entries store the shifted scaled lower value, keyed by the
same coarse fingerprint as the immutable archived settlement. -/
structure BoundaryCache where
  length : ℕ
  entry : ℕ → ℕ × ℕ

def cacheEntryOK (C : BoundaryCache) (i : ℕ) : Bool :=
  let e := C.entry i
  decide (Archive.lowLookup e.1 = ((e.2 : ℚ)-nodeShift)/nodeS)

/-- The hint need not be the canonical index. Its range, inventory key,
value, and the below-cap branch are all checked before it is used. -/
def cachedBoundaryOK (C : BoundaryCache) (hint : ℕ) (s : NodeStock) (t : ℕ) : Bool :=
  let l := s.1.map coarse
  decide (hint < C.length ∧ l.count .mixed < capM ∧
    (C.entry hint).1 = fingerprint l ∧ (C.entry hint).2 = t ∧ t ≤ nodeCap)

theorem cached_boundary_sound (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hint : ℕ) (s : NodeStock) (t : ℕ) (h : cachedBoundaryOK C hint s t = true) :
    nodeBoundary s = ((t : ℚ)-nodeShift)/nodeS ∧ t ≤ nodeCap := by
  have hh : hint < C.length ∧ (s.1.map coarse).count .mixed < capM ∧
      (C.entry hint).1 = fingerprint (s.1.map coarse) ∧ (C.entry hint).2 = t ∧ t ≤ nodeCap := of_decide_eq_true h
  obtain ⟨hi,hcount,hkey,hvalue,hcap⟩ := hh
  have he : Archive.lowLookup (C.entry hint).1 = (((C.entry hint).2 : ℚ)-nodeShift)/nodeS :=
    of_decide_eq_true (hc hint hi)
  rw [hkey,hvalue] at he
  refine ⟨?_,hcap⟩
  change fastSettleList Archive.lowLookup (s.1.map coarse) = _
  rw [fastSettleList,if_pos hcount]
  exact he

/-- Faster verification of precisely the same packed certificate. The
cache is an untrusted lookup hint; it cannot change the settlement. -/
def rowCachedOK (C : BoundaryCache) (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ)
    (j : Fin (r+1)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  (cachedBoundaryOK C (hint j.val) s (T.terminal j) &&
    (stopNode 3 s || (List.finRange (4+2*k)).all (rowStepOK r k row s j))) && T.packedOK g 3 H j

theorem row_cached_sound (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (j : Fin (r+1))
    (h : rowCachedOK C hint r k row H j = true) : rowPackedOK r k row H j = true := by
  obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hA
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_,h₂⟩,hB⟩
  exact decide_eq_true (cached_boundary_sound C hc (hint j.val) ((codeGraph r k row).stock j)
    ((codeTable r k row).terminal j) h₁)

/-- Check a half-open interval without traversing the entire node graph
or manufacturing a graph-sized list per page. -/
def localBlock {N : ℕ} (ok : Fin N → Bool) (start count : ℕ) : Bool :=
  (List.range' start count).all fun j => if h : j < N then ok ⟨j,h⟩ else true

theorem local_block_sound {N : ℕ} (ok : Fin N → Bool) (start count : ℕ)
    (h : localBlock ok start count = true) (j : Fin N) (hj : start ≤ j.val ∧ j.val < start+count) : ok j = true := by
  have he := List.all_eq_true.mp h j.val (List.mem_range'_1.mpr hj)
  simpa only [dif_pos j.isLt,Fin.eta] using he

end BFAsymptotic.ExactNode
