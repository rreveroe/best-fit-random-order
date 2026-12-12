import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

namespace BFAbsolute.Head.NumericsFull

/-- Medium labels are `0, ..., k-1`; large label `x ≥ k` fits a bare
waiting medium `m` exactly when `m ≤ x-k`. -/
def NoPairSuffix (k : ℕ) : Option ℕ → List ℕ → Prop
  | _, [] => True
  | w, x :: xs =>
    if x < k then NoPairSuffix k (if w.isNone then some x else none) xs
    else (∀ m ∈ w, x-k < m) ∧ NoPairSuffix k w xs

/-- The frozen E2 projection predicate, not an assertion about the BF run.
The two permitted prefixes are disjoint: a mixed two-letter prefix, or three
medium labels. The waiting slot starts empty after either prefix. -/
def E2 (k : ℕ) (w : List ℕ) : Prop :=
  (∃ x y xs, w = x :: y :: xs ∧ ((x < k ∧ k ≤ y) ∨ (k ≤ x ∧ y < k)) ∧ NoPairSuffix k none xs) ∨
  (∃ x y z xs, w = x :: y :: z :: xs ∧ x < k ∧ y < k ∧ z < k ∧ NoPairSuffix k none xs)

/-- Prefix phases followed by the actual waiting slot, which keeps the
identity of the unmatched medium label, not merely its type. -/
inductive State where
  | start | afterMedium | afterLarge | twoMedium
  | wait (m : Option ℕ)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

open State

/-- A rejected move has no continuation. A second medium in the suffix
consumes the bare waiting medium; a large label never installs one. -/
def advance (k : ℕ) (s : State) (x : ℕ) : Option State :=
  match s with
  | start => some (if x < k then afterMedium else afterLarge)
  | afterMedium => some (if x < k then twoMedium else wait none)
  | afterLarge => if x < k then some (wait none) else none
  | twoMedium => if x < k then some (wait none) else none
  | wait w =>
    if x < k then some (wait (if w.isNone then some x else none))
    else match w with
      | none => some (wait none)
      | some m => if m ≤ x-k then none else some (wait (some m))

def terminal : State → Bool
  | wait _ => true
  | _ => false

/-- Executable recognition of the projected event. -/
def run (k : ℕ) : State → List ℕ → Bool
  | s, [] => terminal s
  | s, x :: xs => (advance k s x).elim false (fun t => run k t xs)

theorem run_wait_iff (k : ℕ) (w : Option ℕ) (xs : List ℕ) :
    run k (wait w) xs = true ↔ NoPairSuffix k w xs := by
  induction xs generalizing w with
  | nil => simp [run, terminal, NoPairSuffix]
  | cons x xs ih =>
    by_cases h : x < k
    · simp [run, advance, NoPairSuffix, h, ih]
    · cases w with
      | none => simp [run, advance, NoPairSuffix, h, ih]
      | some m =>
        by_cases h' : m ≤ x-k
        · simp [run, advance, NoPairSuffix, h, h', Nat.not_lt.mpr h']
        · simp [run, advance, NoPairSuffix, h, h', Nat.lt_of_not_ge h', ih]

theorem run_e2_iff (k : ℕ) (xs : List ℕ) : run k start xs = true ↔ E2 k xs := by
  cases xs with
  | nil => simp [run, terminal, E2]
  | cons x xs =>
    cases xs with
    | nil => by_cases hx : x < k <;> simp [run, terminal, advance, E2, hx]
    | cons y xs =>
      by_cases hx : x < k <;> by_cases hy : y < k
      · cases xs with
        | nil => simp [run, terminal, advance, E2, hx, hy, Nat.not_le.mpr hx]
        | cons z xs =>
          by_cases hz : z < k <;>
            simp [run, advance, E2, hx, hy, hz, Nat.not_le.mpr hx, Nat.not_le.mpr hy, run_wait_iff]
      · simp [run, advance, E2, hx, hy, Nat.le_of_not_gt hy, run_wait_iff]
        intro a b c t h₁ h₂ h₃ h₄ h₅
        omega
      · simp [run, advance, E2, hx, hy, Nat.le_of_not_gt hx, run_wait_iff]
        intro a b c t h₁ h₂ h₃ h₄
        omega
      · simp [run, advance, E2, hx, hy]
        intro a b c t h₁ h₂ h₃ h₄
        omega

/-- The elementary recursion enumerating permutations by the first label.
Its fuel equals the number of available labels in all uses below. -/
def enumerate : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, s => s.flatMap (fun x => (enumerate n (s.erase x)).map (x :: ·))

theorem mem_enumerate (n : ℕ) (s w : List ℕ) (hs : s.length = n) :
    w ∈ enumerate n s ↔ w.Perm s := by
  induction n generalizing s w with
  | zero =>
    have h : s = [] := List.length_eq_zero_iff.mp hs
    subst s
    simp [enumerate]
  | succ n ih =>
    constructor
    · intro h
      rw [enumerate, List.mem_flatMap] at h
      obtain ⟨x, hx, ht⟩ := h
      obtain ⟨t, htail, rfl⟩ := List.mem_map.mp ht
      have hl : (s.erase x).length = n := by simp [hs, hx]
      exact ((ih _ _ hl).mp htail).cons x |>.trans (List.perm_cons_erase hx).symm
    · intro h
      cases w with
      | nil => have := h.length_eq; simp_all
      | cons x t =>
        have hx : x ∈ s := h.mem_iff.mp (by simp)
        have hl : (s.erase x).length = n := by simp [hs, hx]
        have ht : t.Perm (s.erase x) := List.Perm.cons_inv (h.trans (List.perm_cons_erase hx))
        rw [enumerate]
        apply List.mem_flatMap.mpr
        exact ⟨x, hx, List.mem_map.mpr ⟨t, (ih _ _ hl).mpr ht, rfl⟩⟩

theorem enumerate_nodup (n : ℕ) (s : List ℕ) (hs : s.Nodup) : (enumerate n s).Nodup := by
  induction n generalizing s with
  | zero => simp [enumerate]
  | succ n ih =>
    rw [enumerate, List.nodup_flatMap]
    refine ⟨fun x _ => List.Nodup.map (fun _ _ he => (List.cons.inj he).2)
      (ih (s.erase x) (hs.erase x)), ?_⟩
    apply hs.imp
    intro x y hxy t ht hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨u, _, he⟩ := List.mem_map.mp hy
    exact hxy (List.cons.inj he).1.symm

/-- A continuation count given the first label chosen from `available`. -/
def branch (k : ℕ) (next : State → List ℕ → ℕ) (s : State) (available : List ℕ) (x : ℕ) : ℕ :=
  (advance k s x).elim 0 (fun t => next t (available.erase x))

/-- Executable integer recurrence. No unlabeled approximation: different
available labels are summed as different choices. -/
def count (k : ℕ) : ℕ → State → List ℕ → ℕ
  | 0, s, _ => if terminal s then 1 else 0
  | n+1, s, a => (a.map (branch k (count k n) s a)).sum

private theorem length_filter_map_cons (k : ℕ) (s : State) (x : ℕ) (l : List (List ℕ)) :
    ((l.map (x :: ·)).filter (run k s)).length =
    (advance k s x).elim 0 (fun t => (l.filter (run k t)).length) := by
  rw [List.filter_map, List.length_map]
  cases h : advance k s x <;> simp [Function.comp_def, run, h]

theorem count_eq_enumerate (k n : ℕ) (s : State) (a : List ℕ) :
    count k n s a = ((enumerate n a).filter (run k s)).length := by
  induction n generalizing s a with
  | zero => cases s <;> simp [count, enumerate, run, terminal]
  | succ n ih =>
    rw [count, enumerate, List.filter_flatMap, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [length_filter_map_cons, branch]
    cases advance k s x <;> simp [ih]

/-- Exact count of the event on the usual distinct-label permutation list. -/
theorem count_eq_permutations (k : ℕ) (s : State) (a : List ℕ) (ha : a.Nodup) :
    count k a.length s a = (a.permutations.filter (run k s)).length := by
  rw [count_eq_enumerate]
  have he : (enumerate a.length a).Perm a.permutations := by
    apply List.perm_ext_iff_of_nodup (enumerate_nodup _ _ ha) (List.nodup_permutations _ ha) |>.mpr
    intro w
    rw [mem_enumerate _ _ _ rfl, List.mem_permutations]
  exact (he.filter _).length_eq

/-- Local equations used by the certificate producer. -/
def choices (k n : ℕ) (s : State) (a xs : List ℕ) : ℕ :=
  (xs.map (branch k (count k n) s a)).sum

theorem choices_certificate (k n : ℕ) (s : State) (a : List ℕ) (x : ℕ) (xs : List ℕ)
    (v t z : ℕ) (hv : branch k (count k n) s a x = v)
    (ht : choices k n s a xs = t) (hz : v+t = z) : choices k n s a (x :: xs) = z := by
  unfold choices at *
  rw [List.map_cons, List.sum_cons, hv, ht, hz]

theorem count_certificate (k n : ℕ) (s : State) (a : List ℕ) (v : ℕ)
    (h : choices k n s a a = v) : count k (n+1) s a = v := h

def e2Count (k : ℕ) : ℕ := count k (2*k) start (List.range (2*k))

def e2Rate (k : ℕ) : ℚ := (e2Count k : ℚ) / (Nat.factorial (2*k) : ℚ)

theorem e2Count_eq_filtered (k : ℕ) :
    e2Count k = (((List.range (2*k)).permutations).filter (run k start)).length := by
  unfold e2Count
  simpa using count_eq_permutations k start (List.range (2*k)) List.nodup_range

open scoped BigOperators

/-- Read the labelled core permutation as its chronological list of ranks. -/
def labelledWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn (fun i => (π i : ℕ))

private theorem labelledWord_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (labelledWord π).Perm (List.range n) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (Fin.val_injective.comp π.injective))
    List.nodup_range).mpr
  intro x
  change x ∈ List.ofFn (fun i => (π i : ℕ)) ↔ x ∈ List.range n
  rw [List.mem_ofFn, List.mem_range]
  exact ⟨fun ⟨i, h⟩ => h ▸ (π i).isLt,
    fun h => ⟨π.symm ⟨x,h⟩, by simp⟩⟩

private def permEmbedding (n : ℕ) : Equiv.Perm (Fin n) ↪ List ℕ where
  toFun := labelledWord
  inj' := by
    intro π σ h
    ext i
    have he := congrArg (fun w : List ℕ => w[(i : ℕ)]?) h
    simpa [labelledWord, List.getElem?_ofFn, i.isLt] using he

/-- There is exactly one list in the permutation enumeration per labelled
permutation: injection plus equality of the two factorial cardinalities. -/
theorem permWord_finset (n : ℕ) : Finset.univ.map (permEmbedding n) = (List.range n).permutations.toFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (labelledWord_perm p))
  · simp [List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
      List.length_permutations, Fintype.card_perm]

/-- The normalized integer count equals the expectation of the executable
indicator on a uniform labelled order. `run_e2_iff` identifies this with E2. -/
theorem e2Rate_eq_uniform (k : ℕ) :
    e2Rate k = 𝔼 π : Equiv.Perm (Fin (2*k)),
      (if run k start (labelledWord π) then 1 else 0 : ℚ) := by
  classical
  let n := 2*k
  let ws := (List.range n).permutations
  let good (w : List ℕ) := run k start w = true
  have hmap : (Finset.univ.filter (fun p => good (labelledWord p))).map (permEmbedding n) =
      ws.toFinset.filter good := by
    rw [← permWord_finset n]
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨⟨π,rfl⟩,hπ⟩
    · rintro ⟨⟨π,rfl⟩,hπ⟩
      exact ⟨π,hπ,rfl⟩
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map, ← List.toFinset_filter,
    List.toFinset_card_of_nodup ((List.nodup_permutations _ List.nodup_range).filter _)] at hcard
  rw [e2Rate, e2Count_eq_filtered, Fintype.expect_eq_sum_div_card, Fintype.card_perm,
    Fintype.card_fin, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  exact congrArg (fun a : ℕ => (a : ℚ)) hcard.symm

end BFAbsolute.Head.NumericsFull
