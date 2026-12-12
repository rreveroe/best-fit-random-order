import BFAsymptotic.PackedNodeTable
import BFAsymptotic.NodeLowArchive

namespace BFAsymptotic.ExactNode
open TierKey Finset Bellman

/-- One static row: encoded inventory, successors, opening bits, shifted
boundary numerator, and all time slices in one modular checkpoint. -/
structure PackedRow where
  stock : ℕ
  jumps : ℕ
  openings : ℕ
  term : ℕ
  code : ℕ
  deriving Inhabited

def slotNat (x base i : ℕ) : ℕ := x/base^i % base

abbrev nodeS : ℕ := 13800000000
abbrev nodeDebit : ℕ := 4900000000
abbrev nodeShift : ℕ := 1000000000000000
abbrev nodeCap : ℕ := 2000000000000000
abbrev nodeRadix : ℕ := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533056

abbrev nodeBoundary := finish (fastSettlement Archive.lowLookup) ∘ remember

def codeGraph (r k : ℕ) (row : ℕ → PackedRow) : Graph (r+1) (4+2*k) where
  stock j := (unpackTierStock 24 (row j.val).stock,decide (j.val ≠ 0))
  jump j a := Fin.ofNat (r+1) (slotNat (row j.val).jumps (r+1) a.val)

def codeWeights (k : ℕ) (a : Fin (4+2*k)) : ℕ :=
  let l := codedAlphabet k a
  colorWeight (color l) * (if outer (color l) then 1 else k)

def codeTable (r k : ℕ) (row : ℕ → PackedRow) : PackedTable (r+1) (4+2*k) where
  code j := (row j.val).code
  terminal j := (row j.val).term
  openings j a := slotNat (row j.val).openings 2 a.val
  weights := codeWeights k
  D := 23*k
  S := nodeS
  debit := nodeDebit
  shift := nodeShift
  cap := nodeCap
  radix := nodeRadix

abbrev codeType (k : ℕ) := letterOfNode ∘ codedAlphabet k
abbrev codeMass (k : ℕ) := nodeMass k ∘ codedAlphabet k

/-- Shared static work: a decoded jump must be exact, including its
opening bit. Computing both columns together avoids repeating the
physical selection and the canonical successor construction. -/
def rowStepOK (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1)) (a : Fin (4+2*k)) : Bool :=
  let out := eval (codeType k a) s.1
  decide ((codeGraph r k row).stock ((codeGraph r k row).jump j a) = sealStock 3 (canonical out.1,true) ∧
    (codeTable r k row).openings j a = out.2)

def rowPackedOK (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (j : Fin (r+1)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  (decide (nodeBoundary s = ((T.terminal j : ℚ)-T.shift)/T.S ∧ T.terminal j ≤ T.cap) &&
    (stopNode 3 s || (List.finRange (4+2*k)).all (rowStepOK r k row s j))) && T.packedOK g 3 H j

/-- Every signed value from the packed checker uses the same audited low
lookup and the same physical cutoff as the first-node proof. -/
theorem packed_node_valid (r k : ℕ) (row : ℕ → PackedRow) (p : LayerScale)
    (hk : 0 < k) (hweight : ∑ a, codeWeights k a = 23*k)
    (hmass : ∑ a, codeMass k a = 1)
    (hprob : ∀ a, codeMass k a = (codeWeights k a : ℚ)/(23*k : ℕ))
    (hradix : (23*k)^22*(nodeCap+nodeS*22) < nodeRadix)
    (hstart : (codeGraph r k row).stock (0 : Fin (r+1)) = ([],false))
    (hok : ∀ j, rowPackedOK r k row 22 j = true) :
    nodeAverage 22 3 k p (fastSettlement Archive.lowLookup) rate =
      ((((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*k : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22)) /
        (nodeS*((23*k : ℕ) : ℚ)^22) := by
  let g := codeGraph r k row
  let T := codeTable r k row
  have hstat (j : Fin (r+1)) :
      (nodeBoundary (g.stock j) = ((T.terminal j : ℚ)-T.shift)/T.S ∧ T.terminal j ≤ T.cap) ∧
      (stopNode 3 (g.stock j) || (List.finRange (4+2*k)).all (rowStepOK r k row (g.stock j) j)) = true := by
    have h := (Bool.and_eq_true_iff.mp (hok j)).1
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2⟩
  have hstep (j : Fin (r+1)) (hs : ¬stopNode 3 (g.stock j) = true) (a : Fin (4+2*k)) :
      g.stock (g.jump j a) = sealedNext 3 (g.stock j) (codeType k a) ∧
        T.openings j a = (eval (codeType k a) (g.stock j).1).2 := by
    have hm := (Bool.or_eq_true_iff.mp (hstat j).2).resolve_left hs
    exact of_decide_eq_true (List.all_eq_true.mp hm a (by simp))
  have hj (j : Fin (r+1)) (hs : ¬stopNode 3 (g.stock j) = true) (a : Fin (4+2*k)) :
      g.stock (g.jump j a) = sealedNext 3 (g.stock j) (codeType k a) := (hstep j hs a).1
  have hp (j : Fin (r+1)) (hs : ¬stopNode 3 (g.stock j) = true) (a : Fin (4+2*k)) :
      payNode rate (g.stock j) (codeType k a) = ((T.S : ℚ)*T.openings j a-T.debit)/T.S := by
    rw [(hstep j hs a).2]
    unfold payNode stepNet
    change ((eval (codeType k a) (g.stock j).1).2 : ℚ)-(49/138) =
      ((13800000000 : ℚ)*(eval (codeType k a) (g.stock j).1).2-4900000000)/13800000000
    ring
  have ho (j : Fin (r+1)) (a : Fin (4+2*k)) : T.openings j a ≤ 1 := by
    have h := Nat.mod_lt (((row j.val).openings)/2^a.val) (by decide : 0 < 2)
    exact Nat.le_of_lt_succ h
  have hdec : T.debit ≤ T.S := by change nodeDebit ≤ nodeS; decide
  have hD : 0 < T.D := Nat.mul_pos (by decide) hk
  have hs := PackedTable.packed_table_sound g T (codeType k) 3 22 (codeMass k) rate nodeBoundary
    hD (by change 0 < nodeS; decide) hweight hmass hprob hj (fun j => (hstat j).1.1) hp hdec (fun j => (hstat j).1.2) ho hradix
    (fun j => (Bool.and_eq_true_iff.mp (hok j)).2) (0 : Fin (r+1))
  rw [show g.stock (0 : Fin (r+1)) = ([],false) from hstart] at hs
  rw [indexed_node_average (codedAlphabet k)]
  refine (Finset.sum_congr rfl (fun w _ => congrArg (fun x => (∏ i, codeMass k (w i))*x)
    (sealed_score (codeType k) 3 (fastSettlement Archive.lowLookup) rate 22 ([],false) w).symm)).trans hs.symm

end BFAsymptotic.ExactNode
