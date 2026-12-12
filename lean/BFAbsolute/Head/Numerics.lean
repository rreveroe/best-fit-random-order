import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BFAbsolute.Head.Numerics

/-- Letters of the comparison walk, with steps in sixths. -/
inductive Letter where
  | up | down | small
  deriving DecidableEq

open Letter

/-- Words are stored with the last chronological letter first. -/
def words (a b c : ℕ) : List (List Letter) :=
  if a + b + c = 0 then [[]] else
    (match a with | 0 => [] | a+1 => (words a b c).map (up :: ·)) ++
    (match b with | 0 => [] | b+1 => (words a b c).map (down :: ·)) ++
    (match c with | 0 => [] | c+1 => (words a b c).map (small :: ·))
termination_by a + b + c

/-- The enumeration contains all words of the prescribed composition. -/
theorem mem_words_iff (w : List Letter) (a b c : ℕ) :
    w ∈ words a b c ↔ w.count up = a ∧ w.count down = b ∧ w.count small = c := by
  induction w generalizing a b c with
  | nil =>
    rw [words.eq_def]
    cases a <;> cases b <;> cases c <;> simp [List.mem_map]
  | cons l w ih =>
    rw [words.eq_def]
    cases l <;> cases a <;> cases b <;> cases c <;>
      simp [List.mem_map, ih]

private def branch (l : Letter) (n : ℕ) (f : ℕ → List (List Letter)) : List (List Letter) :=
  match n with | 0 => [] | n+1 => (f n).map (l :: ·)

private theorem branch_nodup (l : Letter) (n : ℕ) (f : ℕ → List (List Letter))
    (hf : ∀ j, n = j+1 → (f j).Nodup) : (branch l n f).Nodup := by
  cases n with
  | zero => simp [branch]
  | succ n =>
    exact List.Nodup.map (fun _ _ h => List.cons.inj h |>.2) (hf n rfl)

private theorem branch_head (l : Letter) (n : ℕ) (f : ℕ → List (List Letter))
    {w : List Letter} (hw : w ∈ branch l n f) : ∃ tail, w = l :: tail := by
  cases n with
  | zero => simp [branch] at hw
  | succ n =>
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hw
    exact ⟨v, hv.symm⟩

/-- The type words are equiprobable when sampled uniformly from this list:
no word occurs twice. -/
theorem words_nodup (a b c : ℕ) : (words a b c).Nodup := by
  rw [words.eq_def]
  split
  · simp
  change ((branch up a (fun i => words i b c) ++ branch down b (fun i => words a i c)) ++
    branch small c (fun i => words a b i)).Nodup
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact branch_nodup _ _ _ (fun i hi => words_nodup i b c)
  · exact branch_nodup _ _ _ (fun i hi => words_nodup a i c)
  · intro w hp v hq he
    subst v
    obtain ⟨_, rfl⟩ := branch_head _ _ _ hp
    obtain ⟨_, h⟩ := branch_head _ _ _ hq
    cases h
  · exact branch_nodup _ _ _ (fun i hi => words_nodup a b i)
  · intro w hp v hq he
    subst v
    obtain ⟨_, rfl⟩ := branch_head _ _ _ hq
    rcases List.mem_append.mp hp with hp | hp <;>
      obtain ⟨_, h⟩ := branch_head _ _ _ hp <;> cases h
termination_by a + b + c

/-- Terminal height given the three counts. -/
def level (a b c : ℕ) : ℤ := 2 * (a : ℤ) - 2 * (b : ℤ) - c

def height : List Letter → ℤ
  | [] => 0
  | up :: w => height w + 2
  | down :: w => height w - 2
  | small :: w => height w - 1

/-- The maximum height of a chronological prefix, including the empty one. -/
def peak : List Letter → ℕ
  | [] => 0
  | l :: w => max (height (l :: w)).toNat (peak w)

theorem height_mem_words {a b c : ℕ} {w : List Letter} (hw : w ∈ words a b c) :
    height w = level a b c := by
  rw [words.eq_def] at hw
  split at hw
  · simp at hw
    subst w
    unfold height level
    omega
  · simp only [List.mem_append] at hw
    rcases hw with (h | h) | h
    · cases a with
      | zero => simp at h
      | succ a =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        simp only [height, height_mem_words hv, level, Nat.cast_succ]
        omega
    · cases b with
      | zero => simp at h
      | succ b =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        simp only [height, height_mem_words hv, level, Nat.cast_succ]
        omega
    · cases c with
      | zero => simp at h
      | succ c =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        simp only [height, height_mem_words hv, level, Nat.cast_succ]
        omega
termination_by a + b + c

/-- The mathematical count, without any optimization. -/
def count (h a b c : ℕ) : ℕ := ((words a b c).filter (fun w => decide (peak w ≤ h))).length

private theorem filter_map_length {α β : Type} (s : List α) (f : α → β) (p : β → Bool)
    (q : α → Bool) (H : ∀ x ∈ s, p (f x) = q x) :
    ((s.map f).filter p).length = (s.filter q).length := by
  rw [List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr H)

/-- The three predecessor counts are discarded precisely when the endpoint
exceeds the barrier. No count of permutations is postulated. -/
theorem count_step (h a b c : ℕ) : count h a b c =
    if level a b c > h then 0 else if a + b + c = 0 then 1 else
    (if a = 0 then 0 else count h (a-1) b c) +
    (if b = 0 then 0 else count h a (b-1) c) +
    (if c = 0 then 0 else count h a b (c-1)) := by
  have aux (s : List (List Letter)) (l : Letter)
      (H : ∀ w ∈ s, height (l :: w) = level a b c) :
      (((s.map (l :: ·)).filter (fun w => decide (peak w ≤ h))).length) =
      if level a b c > h then 0 else (s.filter (fun w => decide (peak w ≤ h))).length := by
    split <;> rename_i hh
    · rw [filter_map_length _ _ _ (fun _ => false)]
      · simp
      · intro w hw
        simp only [peak, H w hw, max_le_iff, decide_eq_false_iff_not]
        omega
    · apply filter_map_length
      intro w hw
      simp only [peak, H w hw, max_le_iff]
      have : (level a b c).toNat ≤ h := by omega
      simp [this]
  unfold count
  rw [words.eq_def]
  by_cases hz : a + b + c = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    subst a; subst b; subst c
    simp [level, peak]
  simp only [hz, if_false, List.filter_append, List.length_append]
  have ha : (((match a with | 0 => [] | a+1 => (words a b c).map (up :: ·)).filter
      (fun w => decide (peak w ≤ h))).length) =
      if level a b c > h then 0 else
        if a = 0 then 0 else ((words (a-1) b c).filter (fun w => decide (peak w ≤ h))).length := by
    cases a with
    | zero => simp
    | succ a =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact aux _ up (by intro w hw; simp [height, height_mem_words hw, level]; omega)
  have hb : (((match b with | 0 => [] | b+1 => (words a b c).map (down :: ·)).filter
      (fun w => decide (peak w ≤ h))).length) =
      if level a b c > h then 0 else
        if b = 0 then 0 else ((words a (b-1) c).filter (fun w => decide (peak w ≤ h))).length := by
    cases b with
    | zero => simp
    | succ b =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact aux _ down (by intro w hw; simp [height, height_mem_words hw, level]; omega)
  have hc : (((match c with | 0 => [] | c+1 => (words a b c).map (small :: ·)).filter
      (fun w => decide (peak w ≤ h))).length) =
      if level a b c > h then 0 else
        if c = 0 then 0 else ((words a b (c-1)).filter (fun w => decide (peak w ≤ h))).length := by
    cases c with
    | zero => simp
    | succ c =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact aux _ small (by intro w hw; simp [height, height_mem_words hw, level]; omega)
  rw [ha, hb, hc]
  split <;> simp_all

/-- Build a table in increasing index order; each cell sees the preceding cell. -/
private def chain (step : ℕ → α → α) (init : α) : ℕ → List α
  | 0 => []
  | n+1 =>
    let xs := chain step init n
    xs ++ [step n (xs.getLastD init)]

private theorem chain_eq (step : ℕ → α → α) (init : α) (f : ℕ → α) (n : ℕ)
    (hf : ∀ i < n, step i (if i = 0 then init else f (i-1)) = f i) :
    chain step init n = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, ih (fun i hi => hf i (by omega)), List.range_succ, List.map_append]
    have hl : ((List.range n).map f).getLastD init = if n = 0 then init else f (n-1) := by
      cases n <;> simp [List.range_succ]
    rw [hl, hf n (by omega)]
    rfl

private def lookup (init : α) (l : List α) (i : ℕ) : α := l[i]?.getD init

private theorem lookup_range (init : α) (f : ℕ → α) (n i : ℕ) (hi : i < n) :
    lookup init ((List.range n).map f) i = f i := by
  simp [lookup, hi]

private def cell (h a b c p q r : ℕ) : ℕ :=
  if level a b c > h then 0 else if a + b + c = 0 then 1 else p + q + r

private def row (h a b nc : ℕ) (prevA prevB : List ℕ) : List ℕ :=
  chain (fun c r => cell h a b c (lookup 0 prevA c) (lookup 0 prevB c) r) 0 nc

private def plane (h a nb nc : ℕ) (prevA : List (List ℕ)) : List (List ℕ) :=
  chain (fun b prevB => row h a b nc (lookup [] prevA b) prevB) [] nb

private def cube (h na nb nc : ℕ) : List (List (List ℕ)) :=
  chain (fun a => plane h a nb nc) [] na

private theorem row_eq (h a b nc : ℕ) (p q : List ℕ)
    (hp : ∀ c < nc, lookup 0 p c = if a = 0 then 0 else count h (a-1) b c)
    (hq : ∀ c < nc, lookup 0 q c = if b = 0 then 0 else count h a (b-1) c) :
    row h a b nc p q = (List.range nc).map (count h a b) := by
  apply chain_eq
  intro c hc
  rw [hp c hc, hq c hc, cell]
  exact (count_step h a b c).symm

private def specPlane (h a nb nc : ℕ) : List (List ℕ) :=
  (List.range nb).map (fun b => (List.range nc).map (count h a b))

private theorem plane_eq (h a nb nc : ℕ) :
    plane h a nb nc (if a = 0 then [] else specPlane h (a-1) nb nc) = specPlane h a nb nc := by
  apply chain_eq
  intro b hb
  apply row_eq
  · intro c hc
    split
    · simp [lookup]
    · unfold specPlane
      rw [lookup_range _ _ _ _ hb, lookup_range _ _ _ _ hc]
  · intro c hc
    split
    · rfl
    · exact lookup_range _ _ _ _ hc

private theorem cube_eq (h na nb nc : ℕ) :
    cube h na nb nc = (List.range na).map (fun a => specPlane h a nb nc) := by
  apply chain_eq
  exact fun a _ => plane_eq h a nb nc

/-- Executable bottom-up count of words whose maximum is at most `h`. -/
def below (h a b c : ℕ) : ℕ :=
  lookup 0 (lookup [] (lookup [] (cube h (a+1) (b+1) (c+1)) a) b) c

theorem below_eq_count (h a b c : ℕ) : below h a b c = count h a b c := by
  rw [below, cube_eq, lookup_range _ _ _ _ (Nat.lt_succ_self _)]
  unfold specPlane
  rw [lookup_range _ _ _ _ (Nat.lt_succ_self _), lookup_range _ _ _ _ (Nat.lt_succ_self _)]

/-- Local proof rule for arithmetic certificates. The arguments `p`, `q`, and
`r` are literal predecessor counts, supplied with their equality proofs. -/
theorem count_certificate (h a b c p q r v : ℕ)
    (hp : (if a = 0 then 0 else count h (a-1) b c) = p)
    (hq : (if b = 0 then 0 else count h a (b-1) c) = q)
    (hr : (if c = 0 then 0 else count h a b (c-1)) = r)
    (hv : cell h a b c p q r = v) : count h a b c = v := by
  rw [count_step h a b c, hp, hq, hr]
  exact hv

/-- Above the barrier a certificate need not compute any predecessors. -/
theorem count_above (h a b c : ℕ) (hh : level a b c > h) : count h a b c = 0 := by
  rw [count_step, if_pos hh]

theorem count_above_certificate (h a b c : ℕ) (hh : decide (level a b c > h) = true) :
    count h a b c = 0 := count_above h a b c (of_decide_eq_true hh)

theorem peak_mem_words_le {a b c : ℕ} {w : List Letter} (hw : w ∈ words a b c) :
    peak w ≤ 2*a := by
  have he := height_mem_words hw
  rw [words.eq_def] at hw
  split at hw
  · simp at hw
    simp [hw, peak]
  · simp only [List.mem_append] at hw
    rcases hw with (h | h) | h
    · cases a with
      | zero => simp at h
      | succ a =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        have hrec := peak_mem_words_le hv
        simp only [peak, he, level, max_le_iff]
        constructor <;> omega
    · cases b with
      | zero => simp at h
      | succ b =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        have hrec := peak_mem_words_le hv
        simp only [peak, he, level, max_le_iff]
        constructor <;> omega
    · cases c with
      | zero => simp at h
      | succ c =>
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        have hrec := peak_mem_words_le hv
        simp only [peak, he, level, max_le_iff]
        constructor <;> omega
termination_by a + b + c

/-- Number of equiprobable words, expressed via a barrier that no word exceeds. -/
def total (k : ℕ) : ℕ := count (2*k) k k k

theorem total_eq_length (k : ℕ) : total k = (words k k k).length := by
  unfold total count
  rw [List.filter_eq_self.mpr]
  intro w hw
  exact decide_eq_true (peak_mem_words_le hw)

/-- Tail sum over the consecutive barriers `u` through `u+n-1`. -/
def sumTail (k u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumTail k u n + (total k - count (u+n) k k k)

private theorem excess_step (s : List (List Letter)) (u n : ℕ) :
    (s.map (fun w => min (peak w - u) (n+1))).sum =
    (s.map (fun w => min (peak w - u) n)).sum +
      (s.length - (s.filter (fun w => decide (peak w ≤ u+n))).length) := by
  induction s with
  | nil => simp
  | cons w s ih =>
    have hf := List.length_filter_le (p := fun w => decide (peak w ≤ u+n)) (l := s)
    by_cases hw : peak w ≤ u+n
    · simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons,
        decide_eq_true hw, if_true, ih]
      omega
    · simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons,
        decide_eq_false hw, Bool.false_eq_true, if_false, ih]
      omega

theorem sumTail_eq_clipped (k u n : ℕ) : sumTail k u n =
    ((words k k k).map (fun w => min (peak w - u) n)).sum := by
  induction n with
  | zero => simp [sumTail]
  | succ n ih => rw [sumTail, ih, excess_step, total_eq_length, count]

/-- Exact stop-loss numerator for the comparison walk. -/
theorem sumTail_eq_excess (k u : ℕ) : sumTail k u (2*k-u) =
    ((words k k k).map (fun w => peak w - u)).sum := by
  rw [sumTail_eq_clipped]
  congr 1
  apply List.map_congr_left
  intro w hw
  exact min_eq_left (Nat.sub_le_sub_right (peak_mem_words_le hw) _)

theorem sumTail_certificate (k u n s t v p : ℕ)
    (hs : sumTail k u n = s) (ht : total k = t) (hv : count (u+n) k k k = v)
    (hp : s + (t-v) = p) : sumTail k u (n+1) = p := by
  rwa [sumTail, hs, ht, hv]

/-- The historical top-layer arithmetic: deterministic cap, then one selected
stop-loss bound. This is a bound expression, not a statement about Best Fit. -/
def cap (k : ℕ) : ℕ := 17*k/10

def threshold (k : ℕ) : ℕ := 6*cap k - 9*k - 5

def topRatio (k u : ℕ) : ℚ :=
  (((cap k - 1 : ℕ) : ℚ) +
    (sumTail k u (2*k-u) : ℚ) / (total k : ℚ) / (threshold k - u : ℕ)) / k

theorem topRatio_eq_wordMean (k u : ℕ) : topRatio k u =
    (((cap k - 1 : ℕ) : ℚ) +
      (((words k k k).map (fun w => peak w - u)).sum : ℚ) / (words k k k).length /
        (threshold k - u : ℕ)) / k := by
  rw [topRatio, sumTail_eq_excess, total_eq_length]

theorem topRatio_certificate (k u t s : ℕ) (ht : total k = t)
    (hs : sumTail k u (2*k-u) = s)
    (h : (((cap k - 1 : ℕ) : ℚ) +
      (s : ℚ) / (t : ℚ) / (threshold k - u : ℕ)) / k < (34 / 21 : ℚ)) :
    topRatio k u < 34 / 21 := by
  unfold topRatio
  rwa [ht, hs]

end BFAbsolute.Head.Numerics
