import BFAbsolute.Head.Numerics
import Lean.Elab.Tactic

namespace BFAbsolute.Head.Numerics

open Lean Meta Elab Tactic

private def natRefl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)

/-- Produces a DAG of local checked recurrence applications. In particular,
the untrusted calculation of `v` must agree with the kernel's arithmetic. -/
private def countProof (h a b c : Nat) : Nat × Expr := Id.run do
  let mut tab : Array (Nat × Expr × Expr) := #[]
  let ix (i j l : Nat) := (i * (b+1) + j) * (c+1) + l
  let noneEntry := (0, natRefl 0)
  let entry (table : Array (Nat × Expr × Expr)) (n : Nat) : Nat × Expr :=
    (table[n]!.1, .bvar (table.size - (n+1)))
  for i in [:a+1] do
    for j in [:b+1] do
      for l in [:c+1] do
        let args := #[mkNatLit h, mkNatLit i, mkNatLit j, mkNatLit l]
        let countExpr := mkAppN (mkConst ``count) args
        let eqType (v : Nat) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) countExpr (mkNatLit v)
        if level i j l > h then
          let pf := mkAppN (mkConst ``count_above_certificate) (args.push (mkApp2
            (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
          tab := tab.push (0, eqType 0, pf)
        else
          let (p, hp) := if i = 0 then noneEntry else entry tab (ix (i-1) j l)
          let (q, hq) := if j = 0 then noneEntry else entry tab (ix i (j-1) l)
          let (r, hr) := if l = 0 then noneEntry else entry tab (ix i j (l-1))
          let v := if i+j+l = 0 then 1 else p+q+r
          let pf := mkAppN (mkConst ``count_certificate) (args ++
            #[mkNatLit p, mkNatLit q, mkNatLit r, mkNatLit v, hp, hq, hr, natRefl v])
          tab := tab.push (v, eqType v, pf)
  let pf := tab.foldr (fun (_, t, p) acc => .letE `cell t p acc true) (.bvar 0)
  return (tab[ix a b c]!.1, pf)

/-- Check each barrier as an opaque theorem, so repeated uses of a count
never expand the certificate for another barrier. -/
private def declareCount (h k : Nat) : TacticM (Nat × Expr) := do
  let (v, pf) := countProof h k k k
  let env ← getEnv
  let some parent ← Term.getDeclName? | throwError "ABS-H9 needs a named row theorem"
  let name := parent.str s!"_count_{k}_{h}"
  let lhs := mkAppN (mkConst ``count) (#[h,k,k,k].map mkNatLit)
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) lhs (mkNatLit v)
  unless env.contains name do
    Lean.addDecl (.thmDecl { name, type, value := pf, levelParams := [] })
  return (v, mkConst name)

local elab "h9_total " k:num : tactic => do
  let k := k.getNat
  let (_, pf) ← declareCount (2*k) k
  closeMainGoal `h9_total pf

local elab "h9_sum " k:num u:num : tactic => do
  let k := k.getNat
  let u := u.getNat
  let (t, ht) ← declareCount (2*k) k
  let mut s := 0
  let mut hs := natRefl 0
  for n in [:2*k-u] do
    let (v, hv) ← declareCount (u+n) k
    let p := s + (t-v)
    hs := mkAppN (mkConst ``sumTail_certificate)
      (#[k, u, n, s, t, v, p].map mkNatLit ++ #[hs, ht, hv, natRefl p])
    s := p
  closeMainGoal `h9_sum hs

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- For each row we check the strict cap condition and admissibility of `u`
as well as the strict ratio. No optimality claim about the chosen `u`. -/
def CertifiedRow (k u : ℕ) : Prop :=
  2*cap k > 2+3*k ∧ u < threshold k ∧ topRatio k u < 34/21

theorem row9 : CertifiedRow 9 2 := by
  refine ⟨by decide, by decide, topRatio_certificate 9 2 227873431500 219642372989 ?_ ?_ ?_⟩
  · h9_total 9
  · h9_sum 9 2
  · norm_num [cap, threshold]

theorem row10 : CertifiedRow 10 5 := by
  refine ⟨by decide, by decide, topRatio_certificate 10 5 5550996791340 1288529121320 ?_ ?_ ?_⟩
  · h9_total 10
  · h9_sum 10 5
  · norm_num [cap, threshold]

theorem row11 : CertifiedRow 11 2 := by
  refine ⟨by decide, by decide, topRatio_certificate 11 2 136526995463040 147729231132114 ?_ ?_ ?_⟩
  · h9_total 11
  · h9_sum 11 2
  · norm_num [cap, threshold]

theorem row12 : CertifiedRow 12 5 := by
  refine ⟨by decide, by decide, topRatio_certificate 12 5 3384731762521200 982101318528988 ?_ ?_ ?_⟩
  · h9_total 12
  · h9_sum 12 5
  · norm_num [cap, threshold]

theorem row13 : CertifiedRow 13 8 := by
  refine ⟨by decide, by decide, topRatio_certificate 13 8 84478098072866400 5082683814590933 ?_ ?_ ?_⟩
  · h9_total 13
  · h9_sum 13 8
  · norm_num [cap, threshold]

theorem row14 : CertifiedRow 14 5 := by
  refine ⟨by decide, by decide, topRatio_certificate 14 5 2120572665910728000 726068190198712935 ?_ ?_ ?_⟩
  · h9_total 14
  · h9_sum 14 5
  · norm_num [cap, threshold]

theorem rows9through14 (k : ℕ) (lo : 9 ≤ k) (hi : k ≤ 14) : ∃ u, CertifiedRow k u := by
  have hk : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, row9⟩
  · exact ⟨5, row10⟩
  · exact ⟨2, row11⟩
  · exact ⟨5, row12⟩
  · exact ⟨8, row13⟩
  · exact ⟨5, row14⟩

end BFAbsolute.Head.Numerics
