import BFAsymptotic.NodeBudgetCheck

namespace BFAsymptotic.ExactNode
open TierKey

/-- Decode the proposed integer from least significant digit upwards,
using one small division per index and no repeated exponentiation. -/
def digits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, x => x % base :: digits base n (x / base)

theorem digits_eq_ofFn (base n x : ℕ) : digits base n x = List.ofFn (fun i : Fin n => slotNat x base i.val) := by
  induction n generalizing x with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, List.ofFn_succ, ih]
    have h : slotNat x base (0 : Fin (n+1)).val = x%base := by simp [slotNat]
    rw [h]
    apply congrArg (List.cons (x%base))
    apply congrArg (fun f : Fin n → ℕ => List.ofFn f)
    funext i
    change (x/base/base^i.val)%base = slotNat x base (i.val+1)
    rw [slotNat, Nat.div_div_eq_div_mul, pow_succ']

def runInsert (edge : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [edge]
  | (w,j)::l => if edge.2=j then (edge.1+w,j)::l else edge::(w,j)::l

def compressRuns (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) := edges.foldr runInsert []

private theorem sum_insert_run (f : ℕ → ℕ) (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    ((runInsert a l).map fun (w,j) => w*f j).sum = a.1*f a.2 + (l.map fun (w,j) => w*f j).sum := by
  cases l with
  | nil => simp [runInsert]
  | cons b l =>
    obtain ⟨w,j⟩ := b
    by_cases h : a.2=j
    · simp [runInsert, h, add_mul, add_assoc]
    · simp [runInsert, h]

/-- Consecutive identical successors can be summed with one visit and a
combined integer probability. Nothing can be dropped by compression. -/
theorem sum_compress_runs (f : ℕ → ℕ) (l : List (ℕ × ℕ)) :
    ((compressRuns l).map fun (w,j) => w*f j).sum = (l.map fun (w,j) => w*f j).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((runInsert a (compressRuns l)).map (fun (w,j) => w*f j)).sum = _
    rw [sum_insert_run, ih]
    rfl

/-- Faster exact weighted list for a row. It is proved equal to the old
list including any repetitions or modular index decoding. -/
def jumpRuns (r k : ℕ) (pack : ℕ) : List (ℕ × ℕ) :=
  compressRuns ((List.ofFn (codeWeights k)).zip (digits (r+1) (4+2*k) pack))

theorem sum_jump_runs (r k : ℕ) (row : ℕ → PackedRow) (j : Fin (r+1)) :
    ((jumpRuns r k (row j.val).jumps).map fun (w,t) => w*(row t).code).sum =
    (((codeTable r k row).links (codeGraph r k row) j).map fun (w,t) => w*(codeTable r k row).code t).sum := by
  unfold jumpRuns
  rw [sum_compress_runs (fun t => (row t).code),digits_eq_ofFn]
  have zip_fn {n : ℕ} (a b : Fin n → ℕ) :
      (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i,b i)) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [List.ofFn_succ,List.zip_cons_cons,ih]
  rw [zip_fn (codeWeights k) (fun i : Fin (4+2*k) => slotNat (row j.val).jumps (r+1) i.val)]
  unfold PackedTable.links
  simp only [List.map_ofFn]
  apply congrArg List.sum
  apply congrArg (fun f : Fin (4+2*k) → ℕ => List.ofFn f)
  funext a
  change _ = codeWeights k a*(row ((Fin.ofNat (r+1) (slotNat (row j.val).jumps (r+1) a.val)).val)).code
  have h := Nat.mod_lt ((row j.val).jumps/(r+1)^a.val) (Nat.zero_lt_succ r)
  change slotNat (row j.val).jumps (r+1) a.val < r+1 at h
  rw [show (Fin.ofNat (r+1) (slotNat (row j.val).jumps (r+1) a.val)).val =
    slotNat (row j.val).jumps (r+1) a.val from Nat.mod_eq_of_lt h]
  rfl

def packedRunsOK (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (m : ClockMemo) (j : Fin (r+1)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let rhs := if stopNode 3 (g.stock j) then
      PackedClock.pack nodeRadix (H+1) (fun h => (23*k)^h*(T.terminal j+nodeDebit*h))
    else T.terminal j+nodeRadix*(T.reward j*m.geom+
      ((jumpRuns r k (row j.val).jumps).map fun (w,t) => w*(row t).code).sum)
  decide (T.code j % m.divisor = rhs % m.divisor)

theorem packed_runs_eq (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (m : ClockMemo) (j : Fin (r+1)) :
    packedRunsOK r k row H m j = fastPackedOK r k row H m j := by
  unfold packedRunsOK fastPackedOK
  simp only [sum_jump_runs]

end BFAsymptotic.ExactNode
