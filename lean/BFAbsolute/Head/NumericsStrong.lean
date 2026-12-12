import BFAbsolute.Head.NumericsRows
import BFAbsolute.Head.NumericsLabels
import Lean.Elab.Tactic

namespace BFAbsolute.Head.Numerics

open Lean Meta Elab Tactic

private def natRefl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit n)

/-- Read the integer already certified by a barrier theorem in `NumericsRows`.
This tactic reuses those proof constants instead of recomputing any barrier. -/
private def barrier (k h : Nat) : TacticM (Nat × Expr) := do
  let name := ((`BFAbsolute.Head.Numerics).str s!"row{k}").str s!"_count_{k}_{h}"
  let info ← getConstInfo name
  let some (_, _, rhs) := (← whnf info.type).eq?
    | throwError "invalid barrier certificate {name}: {info.type}"
  let some v ← getNatValue? rhs | throwError "invalid barrier count {rhs}"
  return (v, mkConst name)

local elab "h9_existing_total " k:num : tactic => do
  let k := k.getNat
  let (_, ht) ← barrier k (2*k)
  closeMainGoal `h9_existing_total ht

local elab "h9_existing_sum " k:num u:num : tactic => do
  let k := k.getNat
  let u := u.getNat
  let (t, ht) ← barrier k (2*k)
  let mut s := 0
  let mut hs := natRefl 0
  for n in [:2*k-u] do
    let (v, hv) ← barrier k (u+n)
    let p := s + (t-v)
    hs := mkAppN (mkConst ``sumTail_certificate)
      (#[k, u, n, s, t, v, p].map mkNatLit ++ #[hs, ht, hv, natRefl p])
    s := p
  closeMainGoal `h9_existing_sum hs

private theorem topRatio_lt_of_numbers (k u t s : ℕ) (ht : total k = t)
    (hs : sumTail k u (2*k-u) = s)
    (h : (((cap k - 1 : ℕ) : ℚ) +
      (s : ℚ) / (t : ℚ) / (threshold k - u : ℕ)) / k < (809 / 500 : ℚ)) :
    topRatio k u < 809 / 500 := by
  simpa only [topRatio, ht, hs] using h

theorem row9_strong : topRatio 9 2 < 809/500 := by
  refine topRatio_lt_of_numbers 9 2 227873431500 219642372989 ?_ ?_ ?_
  · h9_existing_total 9
  · h9_existing_sum 9 2
  · norm_num [cap, threshold]

theorem row10_strong : topRatio 10 5 < 809/500 := by
  refine topRatio_lt_of_numbers 10 5 5550996791340 1288529121320 ?_ ?_ ?_
  · h9_existing_total 10
  · h9_existing_sum 10 5
  · norm_num [cap, threshold]

theorem row11_strong : topRatio 11 2 < 809/500 := by
  refine topRatio_lt_of_numbers 11 2 136526995463040 147729231132114 ?_ ?_ ?_
  · h9_existing_total 11
  · h9_existing_sum 11 2
  · norm_num [cap, threshold]

theorem row12_strong : topRatio 12 5 < 809/500 := by
  refine topRatio_lt_of_numbers 12 5 3384731762521200 982101318528988 ?_ ?_ ?_
  · h9_existing_total 12
  · h9_existing_sum 12 5
  · norm_num [cap, threshold]

theorem row13_strong : topRatio 13 8 < 809/500 := by
  refine topRatio_lt_of_numbers 13 8 84478098072866400 5082683814590933 ?_ ?_ ?_
  · h9_existing_total 13
  · h9_existing_sum 13 8
  · norm_num [cap, threshold]

theorem row14_strong : topRatio 14 5 < 809/500 := by
  refine topRatio_lt_of_numbers 14 5 2120572665910728000 726068190198712935 ?_ ?_ ?_
  · h9_existing_total 14
  · h9_existing_sum 14 5
  · norm_num [cap, threshold]

/-- The stronger arithmetic needed by `global_upper_of_parts`, with the very
same admissible thresholds as the historical six rows. -/
theorem rows9through14_strong (k : ℕ) (lo : 9 ≤ k) (hi : k ≤ 14) :
    ∃ u, 2*cap k > 2+3*k ∧ u < threshold k ∧ topRatio k u < 809/500 := by
  have hk : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, row9.1, row9.2.1, row9_strong⟩
  · exact ⟨5, row10.1, row10.2.1, row10_strong⟩
  · exact ⟨2, row11.1, row11.2.1, row11_strong⟩
  · exact ⟨5, row12.1, row12.2.1, row12_strong⟩
  · exact ⟨8, row13.1, row13.2.1, row13_strong⟩
  · exact ⟨5, row14.1, row14.2.1, row14_strong⟩

open scoped BigOperators

/-- Numerical endpoint in the real form used by the labelled top-event
bound. The input is the comparison population, not an actual BF instance. -/
theorem labelled_rows9through14_strong (k : ℕ) (lo : 9 ≤ k) (hi : k ≤ 14)
    (e : LabelOrder k) : ∃ u : ℕ,
    (1 + (3/2 : ℝ) * k < (cap k : ℝ)) ∧
    ((u : ℝ) < 6 * (cap k : ℝ) - 9 * k - 5) ∧
    (((cap k : ℝ) - 1 + (𝔼 σ : Equiv.Perm (Fin (3*k)),
      max (Prefix.peak (Prefix.wordStep (fun i => (increment (e (σ i)).1 : ℝ))) (3*k) - u) 0) /
        (6 * (cap k : ℝ) - 9 * k - 5 - u)) / k < 809/500) := by
  obtain ⟨u, hc, hu, hr⟩ := rows9through14_strong k lo hi
  have hc' : (2 : ℝ) + 3 * k < 2 * cap k := by exact_mod_cast hc
  have hcap : 1 ≤ cap k := by omega
  have h₁ : 9*k ≤ 6*cap k := by unfold threshold at hu; omega
  have h₂ : 5 ≤ 6*cap k - 9*k := by unfold threshold at hu; omega
  have hJ : (threshold k : ℝ) = 6 * (cap k : ℝ) - 9 * k - 5 := by
    simp [threshold, Nat.cast_sub h₂, Nat.cast_sub h₁]
  have hu' : (u : ℝ) < (threshold k : ℝ) := by exact_mod_cast hu
  have hr' : (topRatio k u : ℝ) < (809/500 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt.mpr hr :
      (topRatio k u : ℝ) < (((809/500 : ℚ)) : ℝ))
  rw [topRatio_cast_eq_labelled k u e, Nat.cast_sub hcap, Nat.cast_sub hu.le, hJ] at hr'
  exact ⟨u, by linarith only [hc'], by simpa only [hJ] using hu', by simpa only [Nat.cast_one] using hr'⟩

end BFAbsolute.Head.Numerics
