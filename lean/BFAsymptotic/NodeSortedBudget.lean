import BFAsymptotic.NodeRunArithmetic
import BFAsymptotic.NodeSortedPick

namespace BFAsymptotic.ExactNode
open TierKey Bellman Finset

/-- Definitional equality to `checkOut` after verifying the sorted-picker
hypotheses. Using this Boolean never changes the greedy or stop rule. -/
def sortedBudgetOK (C : BoundaryCache) (hint budget : ℕ → ℕ) (r k : ℕ)
    (row : ℕ → PackedRow) (H : ℕ) (memo : ℕ → ClockMemo) (j : Fin (r+1)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  let d := budget j.val
  (decide (d ≤ H) && cachedBoundaryOK C (hint j.val) s (T.terminal j) &&
    (stopNode 3 s || (codesSorted s.1 && (List.finRange (4+2*k)).all (fun a =>
      checkOut r k row j a (evalSorted (codeType k a) s.1) && decide (d ≤ budget (g.jump j a).val+1))))) &&
    packedRunsOK r k row d (memo d) j

theorem sorted_budget_sound (C : BoundaryCache) (hint budget : ℕ → ℕ) (r k : ℕ)
    (row : ℕ → PackedRow) (H : ℕ) (memo : ℕ → ClockMemo) (j : Fin (r+1))
    (h : sortedBudgetOK C hint budget r k row H memo j = true) :
    rowBudgetOK C hint budget r k row H memo j (List.finRange (4+2*k)) [] = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₁
  let g := codeGraph r k row
  let s := g.stock j
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h₃, ?_⟩, ?_⟩
  · apply Bool.or_eq_true_iff.mpr
    rcases Bool.or_eq_true_iff.mp h₄ with hs | hs
    · exact Or.inl hs
    · obtain ⟨horder,hchecks⟩ := Bool.and_eq_true_iff.mp hs
      refine Or.inr (Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩)
      · unfold fastGroupedJumpsOK
        simp only [List.flatMap_nil,List.append_nil,decide_true,List.all_nil,Bool.and_true,Bool.true_and]
        apply List.all_eq_true.mpr
        intro a ha
        have hcheck := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hchecks a ha)).1
        have henc := decoder_stock_encodable 24 (row j.val).stock
        have he := eval_sorted_eq (codeType k a) s.1 horder henc
        change checkOut r k row j a (evalSorted (codeType k a) s.1) = true at hcheck
        rw [he] at hcheck
        exact hcheck
      · apply List.all_eq_true.mpr
        intro a ha
        exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hchecks a ha)).2
  · rw [packed_runs_eq] at h₂
    exact h₂

/-- Same conclusion as the budgeted full-index theorem, using the
sort-aware kernel checker and run-compressed integer sum. -/
theorem sorted_node_valid (r k : ℕ) (row : ℕ → PackedRow) (p : LayerScale)
    (hint budget : ℕ → ℕ) (memo : ℕ → ClockMemo) (hm : memoTableValid memo k 22)
    (hk : 0 < k) (hweight : ∑ a, codeWeights k a = 23*k)
    (hmass : ∑ a, codeMass k a = 1)
    (hprob : ∀ a, codeMass k a = (codeWeights k a : ℚ)/(23*k : ℕ))
    (hradix : (23*k)^22*(nodeCap+nodeS*22) < nodeRadix)
    (hstart : (codeGraph r k row).stock (0 : Fin (r+1)) = ([],false)) (hroot : 22 ≤ budget 0)
    (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hok : ∀ j, sortedBudgetOK C hint budget r k row 22 memo j = true) :
    nodeAverage 22 3 k p (fastSettlement Archive.lowLookup) rate =
      ((((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*k : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22)) /
        (nodeS*((23*k : ℕ) : ℚ)^22) :=
  budget_node_valid r k row p hint budget memo hm hk hweight hmass hprob hradix hstart hroot
    (List.finRange (4+2*k)) (fun _ => []) C hc (fun j => sorted_budget_sound C hint budget r k row 22 memo j (hok j))

end BFAsymptotic.ExactNode
