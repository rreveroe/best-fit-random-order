import BFAsymptotic.CoarseSettlement

namespace BFAsymptotic.Bellman

/-- A binary search with a fixed fuel; its output is separately compared
against every archived row. No sorting/trust premise is needed for the
soundness of the lower settlement. -/
def lookupInt (a : Array ℕ) (q : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if lo < hi then
      let j := (lo+hi)/2
      let w := a[j]?.getD 0
      let key := w/18446744073709551616
      let z := w%18446744073709551616
      let v : ℤ := if z%2 = 0 then ((z/2 : ℕ) : ℤ) else -((z/2+1 : ℕ) : ℤ)
      if q = key then v
      else if q < key then lookupInt a q fuel lo j
      else lookupInt a q fuel (j+1) hi
    else 0

def lookupScaled (a : Array ℕ) (q : ℕ) : ℚ := (lookupInt a q 11 0 a.size : ℚ) / 100000000

end BFAsymptotic.Bellman
