import BFAsymptotic.PredictableTrials

namespace BFAsymptotic.WarmTrials

/-- The clock here visits just the small arrivals of the fixed block. Large
arrivals and external actions affect the history before the next such visit. -/
inductive Phase where
  | first | awaitOpening | second | awaitPair
  deriving DecidableEq, Repr

open Phase

def wants : Phase → Bool
  | first | second => true
  | _ => false

def credit : Phase → ℕ
  | first => 0
  | awaitOpening | second => 1
  | awaitPair => 2

/-- This is checked at a small arrival; the booleans are read *after* the
placement. Completion counts only a pair with both seeds inside the block.
The two recorded trials are not discarded upon cancellation. -/
structure Outcome where
  opened : Bool
  formed : Bool

def advance (q : Phase) (x : Outcome) : Phase :=
  if x.formed then first else
  match q with
  | first | awaitOpening => if x.opened then second else awaitOpening
  | second | awaitPair => awaitPair

/-- A current-block pair can only form after observing its first seed's
opening, hence after entry into `second` (or after that first trial at the
second stage has already been made). -/
def LegalAt (q : Phase) (x : Outcome) : Prop :=
  x.formed = true → q = second ∨ q = awaitPair

private theorem advance_balance (q : Phase) (x : Outcome) (h : LegalAt q x) :
    credit q + (if wants q then 1 else 0) =
      2*(if x.formed then 1 else 0) + credit (advance q x) := by
  rcases x with ⟨o,f⟩
  cases q <;> cases o <;> cases f <;> simp_all [LegalAt,wants,credit,advance]

structure RunState where
  phase : Phase
  chosen : ℕ
  completed : ℕ

def RunState.tick (s : RunState) (x : Outcome) : RunState :=
  ⟨advance s.phase x, s.chosen + if wants s.phase then 1 else 0,
    s.completed + if x.formed then 1 else 0⟩

/-- All emitted trials are counted, even in the last incomplete epoch. -/
theorem tick_balance (s : RunState) (x : Outcome) (h : LegalAt s.phase x)
    (hi : s.chosen = 2*s.completed+credit s.phase) :
    (s.tick x).chosen = 2*(s.tick x).completed+credit (s.tick x).phase := by
  have he := advance_balance s.phase x h
  simp only [RunState.tick]
  omega

inductive ValidRun : RunState → List Outcome → Prop
  | nil s : ValidRun s []
  | cons s x xs : LegalAt s.phase x → ValidRun (s.tick x) xs → ValidRun s (x :: xs)

/-- The complete epochs account for exactly two emitted trials per pair,
plus at most two trials retained from the unfinished epoch. This does not
assert any distribution conditional on an epoch's completion. -/
theorem run_balance (s : RunState) (xs : List Outcome) (h : ValidRun s xs)
    (hi : s.chosen = 2*s.completed+credit s.phase) :
    let t := xs.foldl RunState.tick s
    t.chosen = 2*t.completed+credit t.phase ∧
      2*t.completed ≤ t.chosen ∧ t.chosen ≤ 2*t.completed+2 := by
  have hcredit (q : Phase) : credit q ≤ 2 := by cases q <;> decide
  induction h with
  | nil s => simp only [List.foldl_nil]; exact ⟨hi,by omega,by have := hcredit s.phase; omega⟩
  | cons s x _ hl _ ih => exact ih (tick_balance s x hl hi)

private theorem emitted_le_ticks (s : RunState) (xs : List Outcome) :
    (xs.foldl RunState.tick s).chosen ≤ s.chosen + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h := ih (s.tick x)
    simp only [List.foldl_cons,List.length_cons]
    have hstep : (s.tick x).chosen ≤ s.chosen+1 := by
      change s.chosen+(if wants s.phase then 1 else 0) ≤ s.chosen+1
      split <;> omega
    omega

/-- A block with n small clock visits can complete at most n/2 pairs.
This is pathwise and includes all visits, not just successful ones. -/
theorem pair_count_le_small_visits (xs : List Outcome) (h : ValidRun ⟨first,0,0⟩ xs) :
    2*(xs.foldl RunState.tick ⟨first,0,0⟩).completed ≤ xs.length := by
  have hb := run_balance ⟨first,0,0⟩ xs h (by rfl)
  have hn := emitted_le_ticks ⟨first,0,0⟩ xs
  exact hb.2.1.trans (by simpa using hn)

end BFAsymptotic.WarmTrials
