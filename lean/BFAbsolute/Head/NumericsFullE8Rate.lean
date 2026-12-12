import BFAbsolute.Head.NumericsFullE8
import Lean.Elab.Tactic

namespace BFAbsolute.Head.NumericsFull.Eight

open Lean Meta Elab Tactic
open Kind State

private theorem step_none (n : ℕ) (p : Pick Kind) (h : next p = none) :
    stepValue (compact n) p = 0 := by simp [stepValue, h]

private theorem step_some (n : ℕ) (p : Pick Kind) (b : List Kind) (v : ℕ)
    (h : next p = some b) (hv : compact n b = v) : stepValue (compact n) p = v := by
  simpa [stepValue, h] using hv

private theorem first_no (n : ℕ) (p : Pick Kind) (h : decide (p.pick = medium) = false) :
    firstValue (compact n) p = 0 := by simp [firstValue, of_decide_eq_false h]

private theorem first_yes (n : ℕ) (p : Pick Kind) (b : List Kind) (v : ℕ)
    (h : p.pick = medium) (hb : p.pre ++ p.post = b) (hv : compact n b = v) :
    firstValue (compact n) p = v := by
  rwa [firstValue, if_pos h, hb]

private def sumPicks (F : Pick Kind → ℕ) (ps : List (Pick Kind)) : ℕ := (ps.map F).sum

private theorem sum_cons_cert (F : Pick Kind → ℕ) (p : Pick Kind) (ps : List (Pick Kind))
    (v t z : ℕ) (hv : F p = v) (ht : sumPicks F ps = t) (hz : v+t = z) : sumPicks F (p::ps) = z := by
  simp only [sumPicks, List.map_cons, List.sum_cons] at ht ⊢
  rwa [hv, ht]

private theorem compact_cert (n : ℕ) (a : List Kind) (v : ℕ)
    (h : sumPicks (stepValue (compact n)) (picks a) = v) : compact (n+1) a = v := h

private theorem first_cert (n : ℕ) (a : List Kind) (v : ℕ)
    (h : sumPicks (firstValue (compact n)) (picks a) = v) : firstCount n a = v := h

private abbrev Key := Nat × List Kind
private abbrev Table := Std.HashMap Key (Nat × Expr)

/-- Untrusted graph search. Every count used from this graph will be checked
against the compact recurrence; missing nodes are errors, not zeros. -/
private partial def visit (todo : List Key) (seen : Std.HashSet Key) : Std.HashSet Key :=
  match todo with
  | [] => seen
  | (n,a) :: rest =>
    if seen.contains (n,a) then visit rest seen else
      let children := if n = 0 then [] else (picks a).filterMap (fun p => (next p).map (n-1, ·))
      visit (children ++ rest) (seen.insert (n,a))

private def nat : Expr := mkConst ``Nat
private def kind : Expr := mkConst ``Kind
private def pickType : Expr := mkApp (mkConst ``Pick) kind
private def listKind : Expr := mkApp (mkConst ``List [0]) kind
private def refl (type value : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) type value
private def natRefl (n : Nat) : Expr := refl nat (mkNatLit n)

private def kindExpr : Kind → Expr
  | medium => mkConst ``Kind.medium
  | large => mkConst ``Kind.large
  | waiting => mkConst ``Kind.waiting

private def listExpr (a : List Kind) : MetaM Expr := mkListLit kind (a.map kindExpr)

private def pickExpr (p : Pick Kind) : MetaM Expr := do
  pure <| mkApp4 (mkConst ``Pick.mk) kind (← listExpr p.pre) (kindExpr p.pick) (← listExpr p.post)

private def proveStep (isFirst : Bool) (n : Nat) (p : Pick Kind) (pe : Expr) (tab : Table) :
    TacticM (Nat × Expr) := do
  let opt := mkApp (mkConst ``Option [0]) listKind
  let args := #[mkNatLit n, pe]
  if isFirst then
    if p.pick = medium then
      let b := p.pre ++ p.post
      let some (v,hv) := tab[(n,b)]? | throwError "missing initial E8 continuation"
      let be ← listExpr b
      pure (v, mkAppN (mkConst ``first_yes)
        (args ++ #[be, mkNatLit v, refl kind (kindExpr medium), refl listKind be, hv]))
    else
      pure (0, mkAppN (mkConst ``first_no)
        (args.push (refl (mkConst ``Bool) (mkConst ``Bool.false))))
  else
    match next p with
    | none => pure (0, mkAppN (mkConst ``step_none)
        (args.push (refl opt (mkApp (mkConst ``Option.none [0]) listKind))))
    | some b =>
      let some (v,hv) := tab[(n,b)]? | throwError "missing E8 continuation"
      let be ← listExpr b
      let h := refl opt (mkApp2 (mkConst ``Option.some [0]) listKind be)
      pure (v, mkAppN (mkConst ``step_some) (args ++ #[be, mkNatLit v, h, hv]))

private def makeProof (isFirst : Bool) (n : Nat) (a : List Kind) (tab : Table) : TacticM (Nat × Expr) := do
  let fName := if isFirst then ``firstValue else ``stepValue
  let f := mkApp (mkConst fName) (mkApp (mkConst ``compact) (mkNatLit n))
  let mut tail := mkApp (mkConst ``List.nil [0]) pickType
  let mut value := 0
  let mut pf := natRefl 0
  for p in (picks a).reverse do
    let pe ← pickExpr p
    let (v,hv) ← proveStep isFirst n p pe tab
    let z := v+value
    pf := mkAppN (mkConst ``sum_cons_cert)
      #[f, pe, tail, mkNatLit v, mkNatLit value, mkNatLit z, hv, pf, natRefl z]
    tail := mkApp3 (mkConst ``List.cons [0]) pickType pe tail
    value := z
  let lemmaName := if isFirst then ``first_cert else ``compact_cert
  pure (value, mkAppN (mkConst lemmaName) #[mkNatLit n, ← listExpr a, mkNatLit value, pf])

private structure Entry where
  key : Key
  value : Nat
  type : Expr
  proof : Expr
  deriving Inhabited

private def makeEntry (key : Key) (tab : Table) : TacticM Entry := do
  let (n,a) := key
  let (value, proof) ← if n = 0 then pure (1, natRefl 1) else makeProof false (n-1) a tab
  let lhs := mkApp2 (mkConst ``compact) (mkNatLit n) (← listExpr a)
  return ⟨key, value, mkApp3 (mkConst ``Eq [1]) nat lhs (mkNatLit value), proof⟩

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

local elab "e8_certificate" : tactic => do
  let some parent ← Term.getDeclName? | throwError "E8 certificate needs a named theorem"
  let roots := (picks colours8).filterMap (fun p =>
    if p.pick = medium then some (15,p.pre ++ p.post) else none)
  let states := (visit roots {}).toArray
  let mut tab : Table := {}
  let mut batch := 0
  for n in [:16] do
    let mut entries := #[]
    for key in states do
      if key.1 = n then
        entries := entries.push (← makeEntry key tab)
        if entries.size = 20 then
          tab ← registerBatch (parent.str s!"_batch_{batch}") entries tab
          batch := batch+1
          entries := #[]
    unless entries.isEmpty do
      tab ← registerBatch (parent.str s!"_batch_{batch}") entries tab
      batch := batch+1
  let (_, pf) ← makeProof true 15 colours8 tab
  closeMainGoal `e8_certificate pf

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem compact_eight_value : firstCount 15 colours8 = 1205092707840 := by e8_certificate

theorem e8Count_eight : e8Count 8 = 1205092707840 := e8Count_eq_compact.trans compact_eight_value

theorem e8Rate_eight : e8Rate 8 = 7472053/129729600 := by
  norm_num [e8Rate, e8Count_eight, Nat.factorial]

open scoped BigOperators

noncomputable def e8Indicator (k : ℕ) (w : List ℕ) : ℚ := by
  classical
  exact if E8 k w then 1 else 0

theorem e8Indicator_eq_run (k : ℕ) (w : List ℕ) :
    e8Indicator k w = (if run k afterLarge w then 1 else 0) := by
  classical
  unfold e8Indicator
  simp only [run_e8_iff]

/-- Exact acceptance probability for the uniform sixteen-label E8 event. -/
theorem e8Event_eight :
    (𝔼 π : Equiv.Perm (Fin 16), e8Indicator 8 (labelledWord π)) = 7472053/129729600 := by
  simp_rw [e8Indicator_eq_run]
  exact (e8Rate_eq_uniform 8).symm.trans e8Rate_eight

end BFAbsolute.Head.NumericsFull.Eight
