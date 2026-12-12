import BFAbsolute.Head.E1Count
import Lean.Elab.Tactic

namespace BFAbsolute.Head.E1Count

open Lean Meta Elab Tactic

private theorem branch_none (n : Nat) (s : State) (a : List Nat) (x : Nat)
    (h : advance s x = none) : branch (count n) s a x = 0 := by simp [branch, h]

private theorem branch_some (n : Nat) (s : State) (a : List Nat) (x : Nat) (t : State) (v : Nat)
    (h : advance s x = some t) (hv : count n t (a.erase x) = v) :
    branch (count n) s a x = v := by simpa [branch, h] using hv

private def choices (n : Nat) (s : State) (a xs : List Nat) : Nat :=
  (xs.map (branch (count n) s a)).sum

private theorem sum_cert (n : Nat) (s : State) (a : List Nat) (x : Nat) (xs : List Nat)
    (v t z : Nat) (hv : branch (count n) s a x = v)
    (ht : choices n s a xs = t) (hz : v+t = z) : choices n s a (x :: xs) = z := by
  unfold choices at *
  rw [List.map_cons, List.sum_cons, hv, ht, hz]

private theorem count_cert (n : Nat) (s : State) (a : List Nat) (v : Nat)
    (h : choices n s a a = v) : count (n+1) s a = v := h

private abbrev Table := Std.HashMap (State × List Nat) (Nat × Expr)

private def natT : Expr := mkConst ``Nat
private def stateT : Expr := mkConst ``State
private def refl (type value : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type value
private def natRefl (n : Nat) : Expr := refl natT (mkNatLit n)

private def optExpr (type : Expr) (v : Option Expr) : Expr :=
  match v with
  | none => mkApp (mkConst ``Option.none [0]) type
  | some x => mkApp2 (mkConst ``Option.some [0]) type x

private def stateExpr (s : State) : Expr :=
  mkApp3 (mkConst ``State.mk) (mkNatLit s.seen)
    (optExpr natT (s.waiting.map mkNatLit)) (optExpr natT (s.guard.map mkNatLit))

/-- The memoization and arithmetic here are only proof producers. The kernel
checks each transition and sum, including the equality between a child's
quoted available list and `a.erase x`. No table result is trusted directly. -/
private partial def certify (parent : Name) (s : State) (a : List Nat) (tab : Table) :
    TacticM (Nat × Expr × Table) := do
  if a.isEmpty then return (1, natRefl 1, tab)
  if let some (v, pf) := tab[(s,a)]? then return (v, pf, tab)
  let n := mkNatLit (a.length-1)
  let se := stateExpr s
  let ae ← mkListLit natT (a.map mkNatLit)
  let opt := mkApp (mkConst ``Option [0]) stateT
  let mut tab := tab
  let mut tail := mkApp (mkConst ``List.nil [0]) natT
  let mut value := 0
  let mut proof := natRefl 0
  for x in a.reverse do
    let xe := mkNatLit x
    let (v, branchProof, newTab) ← match advance s x with
      | none => pure (0, mkAppN (mkConst ``branch_none)
          #[n, se, ae, xe, refl opt (optExpr stateT none)], tab)
      | some t => do
        let (v, child, tab') ← certify parent t (a.erase x) tab
        let te := stateExpr t
        pure (v, mkAppN (mkConst ``branch_some)
          #[n, se, ae, xe, te, mkNatLit v, refl opt (optExpr stateT (some te)), child], tab')
    let z := v+value
    proof := mkAppN (mkConst ``sum_cert)
      #[n, se, ae, xe, tail, mkNatLit v, mkNatLit value, mkNatLit z, branchProof, proof, natRefl z]
    tail := mkApp3 (mkConst ``List.cons [0]) natT xe tail
    value := z
    tab := newTab
  let name := parent.str s!"_node_{tab.size}"
  let lhs := mkApp3 (mkConst ``count) (mkNatLit a.length) se ae
  let type := mkApp3 (mkConst ``Eq [1]) natT lhs (mkNatLit value)
  let derived := mkAppN (mkConst ``count_cert) #[n, se, ae, mkNatLit value, proof]
  Lean.addDecl (.thmDecl {name, type, value := derived, levelParams := []})
  let pf := mkConst name
  return (value, pf, tab.insert (s,a) (value,pf))

local elab "e1_certificate" : tactic => do
  let some parent ← Term.getDeclName? | throwError "E1 certificate needs a named theorem"
  let (_, pf, _) ← certify parent start (List.range 12) {}
  closeMainGoal `e1_certificate pf

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem e1Count_value : e1Count = 15022980 := by e1_certificate

theorem e1Rate_value : e1Rate = 11923/380160 := by
  norm_num [e1Rate, e1Count_value, Nat.factorial]

open NumericsFull (labelledWord)
open scoped BigOperators

/-- Exact acceptance probability of projected E1 on twelve uniform distinct labels. -/
theorem e1Event_twelve :
    (𝔼 π : Equiv.Perm (Fin 12), e1Indicator (labelledWord π)) = 11923/380160 :=
  e1Rate_eq_uniform.symm.trans e1Rate_value

end BFAbsolute.Head.E1Count
