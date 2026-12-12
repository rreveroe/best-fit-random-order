import Mathlib.Data.List.Count

namespace BFAsymptotic

/-- The role, rather than the size, of an item in a bin history. -/
inductive WarmTag where
  | S | L | E
  deriving DecidableEq

instance : BEq WarmTag where
  beq a b := decide (a = b)
instance : LawfulBEq WarmTag where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

/-- `tags` records only additions during the segment, in order. Old boxes
may have empty histories, and no opening is charged for them. -/
structure WarmBin where
  old : Bool
  tags : List WarmTag

structure WarmTotals where
  opens : ℕ := 0
  large : ℕ := 0
  small : ℕ := 0
  extras : ℕ := 0
  pairs : ℕ := 0
  stopped : ℕ := 0
  singleton : ℕ := 0
  other : ℕ := 0
  crossed : ℕ := 0
  debit : ℕ := 0

namespace WarmTotals

def plus (a b : WarmTotals) : WarmTotals :=
  ⟨a.opens + b.opens, a.large + b.large, a.small + b.small,
    a.extras + b.extras, a.pairs + b.pairs, a.stopped + b.stopped,
    a.singleton + b.singleton, a.other + b.other, a.crossed + b.crossed,
    a.debit + b.debit⟩

def gain (a : WarmTotals) : ℕ := a.other + a.stopped + 2 * a.crossed

end WarmTotals

open WarmTag in
def warmBinTotals (b : WarmBin) : WarmTotals :=
  let l := b.tags.count L
  let s := b.tags.count S
  let e := b.tags.count E
  if b.old then
    { large := l, small := s, extras := e, other := s, crossed := l }
  else match b.tags with
  | [] => {}
  | L :: _ => { opens := 1, large := l, small := s, extras := e, other := s }
  | E :: _ =>
    { opens := 1, large := l, small := s, extras := e, other := s,
      debit := if l = 0 then 1 else 0 }
  | [S] => { opens := 1, small := 1, singleton := 1 }
  | S :: S :: _ =>
    { opens := 1, large := l, small := s, extras := e, pairs := 1,
      other := s - 2, crossed := l }
  | S :: L :: _ =>
    { opens := 1, large := l, small := s, extras := e, stopped := 1, other := s - 1 }
  | S :: E :: _ =>
    { opens := 1, large := l, small := s, extras := e, stopped := 1, other := s - 1,
      debit := if l = 0 then 1 else 0 }

def warmTotals (bs : List WarmBin) : WarmTotals :=
  bs.foldr (fun b a => (warmBinTotals b).plus a) {}

private theorem warmBin_balance (b : WarmBin) (h : b.tags.count WarmTag.L ≤ 1) :
    let a := warmBinTotals b
    a.small = 2 * a.pairs + a.stopped + a.singleton + a.other ∧
      a.opens + a.crossed = a.large + a.pairs + a.singleton + a.debit ∧
      a.debit ≤ a.extras := by
  rcases b with ⟨old, tags⟩
  cases old with
  | true => simp [warmBinTotals]
  | false =>
    cases tags with
    | nil => simp [warmBinTotals]
    | cons a as =>
      cases a <;> cases as with
      | nil => simp_all [warmBinTotals]
      | cons k ks =>
        cases k <;> by_cases hz : ks.count WarmTag.L = 0 <;>
          simp_all [warmBinTotals] <;> omega

/-- U1-BK: exact seed and box accounting. It is a deterministic lemma on
physical histories; the hypotheses `at most one L per box` and the bound
on placed E tags are supplied by the legality/trace lemmas, not by probability. -/
theorem warm_accounting (bs : List WarmBin) (u : ℕ)
    (hL : ∀ b ∈ bs, b.tags.count WarmTag.L ≤ 1)
    (hE : (warmTotals bs).extras ≤ u) :
    let a := warmTotals bs
    a.small = 2 * a.pairs + a.stopped + a.singleton + a.other ∧
      2 * a.opens + a.gain = 2 * a.large + 2 * a.debit + a.small + a.singleton ∧
      a.debit ≤ u := by
  have aux (xs : List WarmBin) (hh : ∀ b ∈ xs, b.tags.count WarmTag.L ≤ 1) :
      let a := warmTotals xs
      a.small = 2 * a.pairs + a.stopped + a.singleton + a.other ∧
        a.opens + a.crossed = a.large + a.pairs + a.singleton + a.debit ∧
        a.debit ≤ a.extras := by
    induction xs with
    | nil => simp [warmTotals]
    | cons b xs ih =>
      obtain ⟨hb₁, hb₂, hb₃⟩ := warmBin_balance b (hh b (by simp))
      obtain ⟨ht₁, ht₂, ht₃⟩ := ih (fun e he => hh e (by simp [he]))
      simp only [warmTotals, List.foldr_cons, WarmTotals.plus] at *
      exact ⟨by omega, by omega, by omega⟩
  obtain ⟨h₁, h₂, h₃⟩ := aux bs hL
  exact ⟨h₁, by unfold WarmTotals.gain; omega, Nat.le_trans h₃ hE⟩

end BFAsymptotic
