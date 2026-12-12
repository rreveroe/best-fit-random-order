import BFAsymptotic.BudgetedPackedNode
import BFAsymptotic.NodeGroupedFast

namespace BFAsymptotic.ExactNode
open TierKey Finset Bellman

/-- Constant per-node integer factors are checked on all 23 allowed
remaining horizons, then reused by every row at that horizon. -/
def memoTableValid (m : ℕ → ClockMemo) (k H : ℕ) : Prop := ∀ h ≤ H, (m h).Valid k h

def memoTableOK (m : ℕ → ClockMemo) (k H : ℕ) : Bool := (List.range (H+1)).all fun h =>
  decide ((m h).divisor = nodeRadix^(h+1) ∧ (m h).geom = PackedClock.pack nodeRadix h (fun v => (23*k)^v))

theorem memo_table_sound (m : ℕ → ClockMemo) (k H : ℕ) (ok : memoTableOK m k H = true) : memoTableValid m k H := by
  intro h hh
  unfold ClockMemo.Valid
  exact of_decide_eq_true (List.all_eq_true.mp ok h (List.mem_range.mpr (Nat.lt_succ_of_le hh)))

/-- Like the original modular check, but with only the needed coefficients
at this row. The common exact source/target logic remains untouched. -/
def rowBudgetOK (C : BoundaryCache) (hint budget : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ)
    (memo : ℕ → ClockMemo) (j : Fin (r+1)) (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  let d := budget j.val
  (decide (d ≤ H) && cachedBoundaryOK C (hint j.val) s (T.terminal j) &&
    (stopNode 3 s || (fastGroupedJumpsOK r k row s j direct groups &&
      (List.finRange (4+2*k)).all (fun a => decide (d ≤ budget (g.jump j a).val+1))))) &&
    fastPackedOK r k row d (memo d) j

theorem row_budget_sound (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hint budget : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ)
    (memo : ℕ → ClockMemo) (hm : memoTableValid memo k H) (j : Fin (r+1))
    (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k))
    (h : rowBudgetOK C hint budget r k row H memo j direct groups = true) :
    let g := codeGraph r k row
    let T := codeTable r k row
    let s := g.stock j
    (nodeBoundary s = ((T.terminal j : ℚ)-T.shift)/T.S ∧ T.terminal j ≤ T.cap) ∧
    (stopNode 3 s = false → ∀ a, g.stock (g.jump j a) = sealedNext 3 s (codeType k a) ∧
        T.openings j a = (eval (codeType k a) s.1).2 ∧ budget j.val ≤ budget (g.jump j a).val+1) ∧
    T.packedOK g 3 (budget j.val) j = true := by
  obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hC,hD⟩ := Bool.and_eq_true_iff.mp hA
  obtain ⟨hE,hF⟩ := Bool.and_eq_true_iff.mp hC
  have hlt : budget j.val ≤ H := of_decide_eq_true hE
  let g := codeGraph r k row
  let s := g.stock j
  let T := codeTable r k row
  refine ⟨cached_boundary_sound C hc (hint j.val) s (T.terminal j) hF, ?_,
    fast_packed_sound r k row _ _ (hm _ hlt) j hB⟩
  intro hs a
  have he := (Bool.or_eq_true_iff.mp hD).resolve_left (by rw [hs]; decide)
  obtain ⟨hgrp,hlink⟩ := Bool.and_eq_true_iff.mp he
  have henc := decoder_stock_encodable 24 (row j.val).stock
  have hOK := fast_grouped_jumps_sound r k row s j direct groups henc hgrp a
  have ha : g.stock (g.jump j a) = sealedNext 3 s (codeType k a) ∧
      T.openings j a = (eval (codeType k a) s.1).2 := of_decide_eq_true (fast_step_sound r k row s j a henc hOK)
  exact ⟨ha.1,ha.2,of_decide_eq_true (List.all_eq_true.mp hlink a (by simp))⟩

/-- Same node expectation and same fixed settlement as the previous
checker. Proposals may omit unused upper coefficients, never a path
which can carry positive probability to the root's requested horizon. -/
theorem budget_node_valid (r k : ℕ) (row : ℕ → PackedRow) (p : LayerScale)
    (hint budget : ℕ → ℕ) (memo : ℕ → ClockMemo) (hm : memoTableValid memo k 22)
    (hk : 0 < k) (hweight : ∑ a, codeWeights k a = 23*k)
    (hmass : ∑ a, codeMass k a = 1)
    (hprob : ∀ a, codeMass k a = (codeWeights k a : ℚ)/(23*k : ℕ))
    (hradix : (23*k)^22*(nodeCap+nodeS*22) < nodeRadix)
    (hstart : (codeGraph r k row).stock (0 : Fin (r+1)) = ([],false)) (hroot : 22 ≤ budget 0)
    (direct : List (Fin (4+2*k))) (groups : ℕ → List (OuterGroup k))
    (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hok : ∀ j, rowBudgetOK C hint budget r k row 22 memo j direct (groups j.val) = true) :
    nodeAverage 22 3 k p (fastSettlement Archive.lowLookup) rate =
      ((((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*k : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22)) /
        (nodeS*((23*k : ℕ) : ℚ)^22) := by
  let g := codeGraph r k row
  let T := codeTable r k row
  have hh (j : Fin (r+1)) := row_budget_sound C hc hint budget r k row 22 memo hm j direct (groups j.val) (hok j)
  have hfalse {j : Fin (r+1)} (hs : ¬stopNode 3 (g.stock j) = true) : stopNode 3 (g.stock j) = false :=
    Bool.eq_false_of_not_eq_true hs
  have hpay (j : Fin (r+1)) (hs : ¬stopNode 3 (g.stock j) = true) (a : Fin (4+2*k)) :
      payNode rate (g.stock j) (codeType k a) = ((T.S : ℚ)*T.openings j a-T.debit)/T.S := by
    rw [((hh j).2.1 (hfalse hs) a).2.1]
    unfold payNode stepNet
    change ((eval (codeType k a) (g.stock j).1).2 : ℚ)-(49/138) =
      ((13800000000 : ℚ)*(eval (codeType k a) (g.stock j).1).2-4900000000)/13800000000
    ring
  have ho (j : Fin (r+1)) (a : Fin (4+2*k)) : T.openings j a ≤ 1 :=
    Nat.le_of_lt_succ (Nat.mod_lt (((row j.val).openings)/2^a.val) (by decide : 0 < 2))
  have hs := PackedTable.packed_budget_sound g T (fun j => budget j.val) (codeType k) 3 22 (codeMass k) rate nodeBoundary
    (Nat.mul_pos (by decide) hk) (by change 0 < nodeS; decide) hweight hmass hprob
    (fun j hs a => ((hh j).2.1 (hfalse hs) a).1) (fun j => (hh j).1.1) hpay
    (by change nodeDebit ≤ nodeS; decide) (fun j => (hh j).1.2) ho hradix
    (fun j hs a => ((hh j).2.1 hs a).2.2) (fun j => (hh j).2.2) (0 : Fin (r+1)) hroot
  rw [show g.stock (0 : Fin (r+1)) = ([],false) from hstart] at hs
  rw [indexed_node_average (codedAlphabet k)]
  exact (Finset.sum_congr rfl (fun w _ => congrArg (fun x => (∏ i, codeMass k (w i))*x)
    (sealed_score (codeType k) 3 (fastSettlement Archive.lowLookup) rate 22 ([],false) w).symm)).trans hs.symm

end BFAsymptotic.ExactNode
