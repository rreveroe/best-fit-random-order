import BFAbsolute.Head.NumericsFull

namespace BFAbsolute.Head.E1Count

open NumericsFull (enumerate enumerate_nodup mem_enumerate labelledWord permWord_finset)
open scoped BigOperators

/-- The historical labels are media `0,…,5` and large labels `6+j`, where `j`
indexes large items in nonincreasing size order (ties broken by label).
`seen` has bit `x` set iff label `x` has arrived. `guard` records the largest
index protected by the projection rule, not the identity of a physical bin. -/
structure State where
  seen : Nat
  waiting : Option Nat
  guard : Option Nat
  deriving BEq, Hashable

def start : State := ⟨0, none, none⟩

/-- Number of earlier large labels with index strictly smaller than `j`. -/
def earlier (s : State) (j : Nat) : Nat :=
  ((List.range j).filter (fun i => s.seen.testBit (6+i))).length

/-- The first label must be a medium. Later media must exceed the guard;
large arrivals must not fit the waiting medium (a fit is guaranteed for
`waiting ≤ j`). These are tests on a core order, not on a Best Fit state. -/
def legal (s : State) (x : Nat) : Prop :=
  if x < 6 then s.seen = 0 ∨ s.guard.elim True (· < x)
  else s.seen ≠ 0 ∧ s.waiting.elim True (x-6 < ·)

instance (s : State) (x : Nat) : Decidable (legal s x) := by
  unfold legal
  split <;> cases s.guard <;> cases s.waiting <;> dsimp <;> infer_instance

/-- The first medium leaves no waiting medium. The other media alternate
between installing and consuming the waiting medium. A large arrival raises
the guard to at least its index if three smaller large indices precede it. -/
def step (s : State) (x : Nat) : State :=
  let seen := s.seen ||| (1 <<< x)
  if x < 6 then
    ⟨seen, if s.seen = 0 ∨ s.waiting.isSome then none else some x, s.guard⟩
  else
    let j := x-6
    ⟨seen, s.waiting, if 3 ≤ earlier s j then some (s.guard.elim j (max j)) else s.guard⟩

def suffix : State → List Nat → Prop
  | _, [] => True
  | s, x :: xs => legal s x ∧ suffix (step s x) xs

/-- Frozen projected E1 event, intended for permutations of the twelve
distinct core labels. No actual BF implication is part of the definition. -/
def E1 (w : List Nat) : Prop := suffix start w

def advance (s : State) (x : Nat) : Option State :=
  if legal s x then some (step s x) else none

def run : State → List Nat → Bool
  | _, [] => true
  | s, x :: xs => (advance s x).elim false (fun t => run t xs)

theorem run_iff (s : State) (w : List Nat) : run s w = true ↔ suffix s w := by
  induction w generalizing s with
  | nil => simp [run, suffix]
  | cons x xs ih => by_cases h : legal s x <;> simp [run, advance, suffix, h, ih]

theorem run_e1_iff (w : List Nat) : run start w = true ↔ E1 w := run_iff _ _

def branch (F : State → List Nat → Nat) (s : State) (a : List Nat) (x : Nat) : Nat :=
  (advance s x).elim 0 (fun t => F t (a.erase x))

/-- Sum one branch per available label, including branches with equal values. -/
def count : Nat → State → List Nat → Nat
  | 0, _, _ => 1
  | n+1, s, a => (a.map (branch (count n) s a)).sum

theorem count_eq_enumerate (n : Nat) (s : State) (a : List Nat) :
    count n s a = ((enumerate n a).filter (run s)).length := by
  induction n generalizing s a with
  | zero => simp [count, enumerate, run]
  | succ n ih =>
    rw [count, enumerate, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [List.filter_map, List.length_map]
    cases h : advance s x <;> simp [Function.comp_def, run, branch, h, ih]

theorem count_eq_permutations (s : State) (a : List Nat) (ha : a.Nodup) :
    count a.length s a = (a.permutations.filter (run s)).length := by
  rw [count_eq_enumerate]
  have h : (enumerate a.length a).Perm a.permutations := by
    apply (List.perm_ext_iff_of_nodup (enumerate_nodup _ _ ha)
      (List.nodup_permutations _ ha)).mpr
    intro w
    rw [mem_enumerate _ _ _ rfl, List.mem_permutations]
  exact (h.filter _).length_eq

def e1Count : Nat := count 12 start (List.range 12)

theorem e1Count_eq_filtered :
    e1Count = ((List.range 12).permutations.filter (run start)).length := by
  simpa [e1Count] using count_eq_permutations start (List.range 12) List.nodup_range

def e1Rate : ℚ := (e1Count : ℚ) / (Nat.factorial 12 : ℚ)

noncomputable def e1Indicator (w : List Nat) : ℚ := by
  classical
  exact if E1 w then 1 else 0

theorem e1Indicator_eq_run (w : List Nat) :
    e1Indicator w = (if run start w then 1 else 0) := by
  classical
  unfold e1Indicator
  simp only [run_e1_iff]

private theorem filtered_card (n : Nat) (p : List Nat → Bool) :
    ((List.range n).permutations.filter p).length =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => p (labelledWord π))).card := by
  classical
  rw [← List.toFinset_card_of_nodup ((List.nodup_permutations _ List.nodup_range).filter _),
    List.toFinset_filter, ← permWord_finset, Finset.filter_map, Finset.card_map]
  rfl

theorem e1Rate_eq_uniform :
    e1Rate = 𝔼 π : Equiv.Perm (Fin 12), e1Indicator (labelledWord π) := by
  classical
  rw [e1Rate, e1Count_eq_filtered, filtered_card]
  simp_rw [e1Indicator_eq_run]
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

end BFAbsolute.Head.E1Count
