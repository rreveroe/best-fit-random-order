import BFAsymptotic.BellmanCertificate

namespace BFAsymptotic.Bellman.Archive

private abbrev radix : ℕ := 18446744073709551616

def digit (n : ℕ) : ℕ := n % radix
def rest (n : ℕ) : ℕ := n / radix

private def take : ℕ → ℕ → List ℕ × ℕ
  | 0, w => ([],w)
  | n+1, w => let (ds,r) := take n (rest w); (digit w :: ds,r)

private def decodeInt (i : ℕ) : ℤ := if i % 2 = 0 then (i/2 : ℕ) else -((i/2+1 : ℕ) : ℤ)

private def takeFraction (w : ℕ) : ℚ × ℕ :=
  ((decodeInt (digit w) : ℚ)/(digit (rest w) : ℚ), rest (rest w))

private def atom (i : ℕ) : CoarseAtom :=
  if i = 0 then .mixed else if i = 1 then .outerPair else
  if i < 8 then .single (letter ⟨(i-2)%6,Nat.mod_lt _ (by decide)⟩) else
  if i < 17 then .triple ((i : ℤ)-10) else
  .innerPair (innerOffset ⟨((i-17)/4)%4,Nat.mod_lt _ (by decide)⟩)
    (innerOffset ⟨(i-17)%4,Nat.mod_lt _ (by decide)⟩)

def decodeRow (w : ℕ) : Row :=
  let (xs,tail) := take (min 12 (digit w)) (rest w)
  let (h,tail) := takeFraction tail
  let (l,_) := takeFraction tail
  ⟨xs.map atom,h,l⟩

private def takeHints (w : ℕ) : List (ℕ × ℕ) × ℕ :=
  let (xs,r) := take (min 4 (digit w)) (rest w)
  (xs.map fun d => (d/4,d%4), r)

def decodeColumn (w : ℕ) : Column :=
  let (xs,tail) := takeHints w
  let (ys,tail) := takeHints tail
  let (h,tail) := takeFraction tail
  let (l,_) := takeFraction tail
  ⟨xs,ys,h,l⟩

end BFAsymptotic.Bellman.Archive
