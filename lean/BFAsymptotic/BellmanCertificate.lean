import BFAsymptotic.ReplicaLift

namespace BFAsymptotic
namespace Bellman

abbrev mAtom := CoarseAtom.mixed
abbrev capM : ℕ := 8
abbrev rate : ℚ := 49/138
abbrev factor : ℚ := 101/100
abbrev highBase : ℚ := 5/4
abbrev highUpper : ℚ := 120403829/100000000
abbrev highLower : ℚ := -180445168/100000000
abbrev startBound : ℚ := 12227752759/11500000000

structure Row where
  stock : List CoarseAtom
  upper : ℚ
  lower : ℚ
  deriving Inhabited

structure Column where
  normal : List (ℕ × ℕ)
  hidden : List (ℕ × ℕ)
  upper : ℚ
  lower : ℚ
  deriving Inhabited

structure Data where
  length : ℕ
  row : ℕ → Row
  col : ℕ → Fin 6 → Column

def letter (j : Fin 6) : CoarseLetter :=
  if h : j.val < 4 then .inner ⟨j.val,h⟩ else if j.val = 4 then .outerSmall else .outerLarge

def weight : Fin 6 → ℕ := ![3,3,1,1,10,5]

def withExtra (d : ℕ) (s : List CoarseAtom) : List CoarseAtom := List.replicate d mAtom ++ s

def sat (r : Row) : Prop := r.stock.count mAtom = capM
instance (r : Row) : Decidable (sat r) := by unfold sat; infer_instance

def destUpper (D : Data) (q : ℕ × ℕ) : ℚ :=
  if q.2 = 0 then (D.row q.1).upper
  else highUpper * highBase ^ inventory (withExtra q.2 (D.row q.1).stock)

def destLower (D : Data) (q : ℕ × ℕ) : ℚ :=
  if q.2 = 0 then (D.row q.1).lower
  else highLower - rate * (23/3) * inventory (withExtra q.2 (D.row q.1).stock)

def destOK (D : Data) (u : List CoarseAtom) (e : ℕ) (q : ℕ × ℕ) : Bool :=
  decide (q.1 < D.length ∧ (e = 0 ∧ q.2 = 0 ∨ sat (D.row q.1)) ∧
    List.Perm (withExtra e u) (withExtra q.2 (D.row q.1).stock))

def moveOK (D : Data) (C : Column) (checkHidden : Bool) (m : List CoarseAtom × ℕ) : Bool :=
  C.normal.any (fun q => destOK D m.1 0 q &&
    decide (destUpper D q ≤ C.upper ∧ C.lower ≤ destLower D q+(m.2 : ℚ))) &&
    (!checkHidden || C.hidden.any (fun q => destOK D m.1 1 q))

-- Each lower column is a lower bound on potential plus immediate openings.
def columnOK (D : Data) (i : ℕ) (j : Fin 6) : Bool :=
  let r := D.row i
  let C := D.col i j
  (envelopeEval (letter j) r.stock).all (moveOK D C (decide (sat r)))

def upperAt (D : Data) (i : ℕ) : ℚ := factor * ((List.ofFn fun j : Fin 6 => (weight j : ℚ) * (D.col i j).upper).sum / 23)

def lowerAt (D : Data) (i : ℕ) : ℚ := (List.ofFn fun j : Fin 6 => (weight j : ℚ) * (D.col i j).lower).sum / 23 - rate

def rowOK (D : Data) (i : ℕ) : Bool :=
  let r := D.row i
  decide (1 ≤ r.upper ∧ (r.stock = [] ↔ i = 0) ∧
    (mAtom ∉ r.stock → r.upper ≤ highUpper ∧ highLower ≤ r.lower) ∧
    (if i = 0 then r.upper = 1 ∧ r.lower = 0 ∧ upperAt D i ≤ startBound
      else upperAt D i ≤ r.upper ∧ r.lower ≤ lowerAt D i)) &&
    (List.finRange 6).all (columnOK D i)

structure Valid (D : Data) : Prop where
  nonempty : 0 < D.length
  rows : ∀ i < D.length, rowOK D i = true

theorem withExtra_bag (k : ℕ) (s : List CoarseAtom) :
    (withExtra k s : EnvelopeStock) = addMixed k (s : EnvelopeStock) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mAtom ::ₘ (withExtra k s : EnvelopeStock) = mAtom ::ₘ addMixed k (s : EnvelopeStock)
    rw [ih]

theorem addMixed_add (a b : ℕ) (s : EnvelopeStock) :
    addMixed a (addMixed b s) = addMixed (a+b) s := by
  induction a with
  | zero => simp [addMixed]
  | succ a ih => rw [Nat.succ_add]; exact congrArg (fun t => mAtom ::ₘ t) ih

theorem sat_mem {r : Row} (h : sat r) : mAtom ∈ r.stock := by
  by_contra hn
  have hzero := List.count_eq_zero_of_not_mem hn
  simp [sat,hzero] at h

end Bellman
end BFAsymptotic
