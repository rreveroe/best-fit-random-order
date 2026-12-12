import BFAbsolute.Head.NumericsFull
import Lean.Elab.Tactic

namespace BFAbsolute.Head.NumericsFull

open Lean Meta Elab Tactic

private abbrev Key := List Nat × State
private abbrev Table := Std.HashMap Key (Nat × Expr)

/-- Collect the reachable states. This is only a proof search: an omitted
state would make production of a complete certificate fail. -/
private partial def reachable (k : Nat) (todo : List Key) (seen : Std.HashSet Key) : Std.HashSet Key :=
  match todo with
  | [] => seen
  | (a,s) :: rest =>
    if seen.contains (a,s) then reachable k rest seen else
      let children := a.filterMap (fun x => (advance k s x).map (fun t => (a.erase x,t)))
      reachable k (children ++ rest) (seen.insert (a,s))

private theorem branch_none (k n : ℕ) (s : State) (a : List ℕ) (x : ℕ)
    (hs : advance k s x = none) : branch k (count k n) s a x = 0 := by
  rw [branch, hs]
  rfl

private theorem branch_some (k n : ℕ) (s : State) (a : List ℕ) (x : ℕ)
    (t : State) (b : List ℕ) (v : ℕ) (hs : advance k s x = some t) (ha : a.erase x = b)
    (hc : count k n t b = v) : branch k (count k n) s a x = v := by
  rw [branch, hs]
  change count k n t (a.erase x) = v
  rwa [ha]

private def nat : Expr := mkConst ``Nat
private def refl (type value : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type value
private def natRefl (n : Nat) : Expr := refl nat (mkNatLit n)

private def stateExpr : State → Expr
  | .start => mkConst ``State.start
  | .afterMedium => mkConst ``State.afterMedium
  | .afterLarge => mkConst ``State.afterLarge
  | .twoMedium => mkConst ``State.twoMedium
  | .wait none => mkApp (mkConst ``State.wait) (mkApp (mkConst ``Option.none [0]) nat)
  | .wait (some m) => mkApp (mkConst ``State.wait) (mkApp2 (mkConst ``Option.some [0]) nat (mkNatLit m))

private structure Entry where
  key : Key
  value : Nat
  type : Expr
  proof : Expr
  deriving Inhabited

private def makeEntry (k : Nat) (key : Key) (tab : Table) : TacticM Entry := do
  let (a,s) := key
  let n := a.length
  let sExpr := stateExpr s
  let aExpr ← mkListLit nat (a.map mkNatLit)
  let param := #[mkNatLit k, mkNatLit (n-1), sExpr, aExpr]
  let (value, proof) ← if n = 0 then do
      let value := if terminal s then 1 else 0
      pure (value, natRefl value)
    else do
      let mut value := 0
      let mut pr := natRefl 0
      let mut tail := mkApp (mkConst ``List.nil [0]) nat
      for x in a.reverse do
        let stateTy := mkConst ``State
        let optTy := mkApp (mkConst ``Option [0]) stateTy
        let opts := fun opt => refl optTy opt
        let branchArgs := param.push (mkNatLit x)
        let (v,hv) ← match advance k s x with
          | none => pure (0, mkAppN (mkConst ``branch_none)
              (branchArgs.push (opts (mkApp (mkConst ``Option.none [0]) stateTy))))
          | some t =>
            let b := a.erase x
            let bExpr ← mkListLit nat (b.map mkNatLit)
            let tExpr := stateExpr t
            match tab[(b,t)]? with
            | some (v,hc) =>
              let hs := opts (mkApp2 (mkConst ``Option.some [0]) stateTy tExpr)
              let hb := refl (mkApp (mkConst ``List [0]) nat) bExpr
              pure (v, mkAppN (mkConst ``branch_some)
                (branchArgs ++ #[tExpr, bExpr, mkNatLit v, hs, hb, hc]))
            | none => throwError "missing E2 certificate predecessor"
        let z := v+value
        pr := mkAppN (mkConst ``choices_certificate)
          (param ++ #[mkNatLit x, tail, mkNatLit v, mkNatLit value, mkNatLit z, hv, pr, natRefl z])
        tail := mkApp3 (mkConst ``List.cons [0]) nat (mkNatLit x) tail
        value := z
      pure (value, mkAppN (mkConst ``count_certificate) (param ++ #[mkNatLit value, pr]))
  let lhs := mkAppN (mkConst ``count) #[mkNatLit k, mkNatLit n, sExpr, aExpr]
  let type := mkApp3 (mkConst ``Eq [1]) nat lhs (mkNatLit value)
  return ⟨key, value, type, proof⟩

/-- A short conjunction packages independently checked states of equal
remaining length. Later states use only their opaque theorem projections. -/
private def registerBatch (name : Name) (entries : Array Entry) (tab : Table) : TacticM Table := do
  let mut type := mkConst ``True
  let mut proof := mkConst ``True.intro
  let mut types := #[]
  for x in entries.reverse do
    types := types.push type
    proof := mkApp4 (mkConst ``And.intro) x.type type x.proof proof
    type := mkApp2 (mkConst ``And) x.type type
  Lean.addDecl (.thmDecl { name, type, value := proof, levelParams := [] })
  let mut tab := tab
  let mut proj := mkConst name
  for i in [:entries.size] do
    let x := entries[i]!
    let right := types[entries.size - i - 1]!
    let leftProof := mkApp3 (mkConst ``And.left) x.type right proj
    tab := tab.insert x.key (x.value, leftProof)
    proj := mkApp3 (mkConst ``And.right) x.type right proj
  return tab

local elab "e2_certificate " k:num : tactic => do
  let some parent ← Term.getDeclName? | throwError "E2 certificate needs a named theorem"
  let k := k.getNat
  let root := (List.range (2*k), State.start)
  let states := (reachable k [root] {}).toArray
  let mut tab : Table := {}
  let mut batch := 0
  for n in [:2*k+1] do
    let mut entries := #[]
    for key in states do
      if key.1.length = n then
        entries := entries.push (← makeEntry k key tab)
        if entries.size = 24 then
          tab ← registerBatch (parent.str s!"_batch_{batch}") entries tab
          batch := batch + 1
          entries := #[]
    unless entries.isEmpty do
      tab ← registerBatch (parent.str s!"_batch_{batch}") entries tab
      batch := batch + 1
  let some (_, pf) := tab[root]? | throwError "missing root E2 certificate"
  closeMainGoal `e2_certificate pf

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The exact number of accepted twelve-label words for the frozen E2 event. -/
theorem e2Count_six : e2Count 6 = 68471424 := by e2_certificate 6

/-- Exact acceptance rate under a uniform ordering of the twelve labels. -/
theorem e2Rate_six : e2Rate 6 = (8491/59400 : ℚ) := by
  norm_num [e2Rate, e2Count_six, Nat.factorial]

open scoped BigOperators

/-- Uniform labelled-permutation form of the exact E2 rate. -/
theorem e2Uniform_six :
    (𝔼 π : Equiv.Perm (Fin 12), (if run 6 .start (labelledWord π) then 1 else 0 : ℚ)) =
      8491/59400 :=
  (e2Rate_eq_uniform 6).symm.trans e2Rate_six

noncomputable def e2Indicator (k : ℕ) (w : List ℕ) : ℚ := by
  classical
  exact if E2 k w then 1 else 0

theorem e2Indicator_eq_run (k : ℕ) (w : List ℕ) :
    e2Indicator k w = (if run k .start w then 1 else 0) := by
  classical
  unfold e2Indicator
  simp only [run_e2_iff]

theorem e2Event_six :
    (𝔼 π : Equiv.Perm (Fin 12), e2Indicator 6 (labelledWord π)) = 8491/59400 := by
  simp_rw [e2Indicator_eq_run]
  exact e2Uniform_six

end BFAbsolute.Head.NumericsFull
