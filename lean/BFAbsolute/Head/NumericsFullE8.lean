import BFAbsolute.Head.NumericsFull

namespace BFAbsolute.Head.NumericsFull.Eight

open State
open scoped BigOperators

/-- Frozen E8 projection: one initial medium, then the no-pair suffix
starting with an empty waiting slot. -/
def E8 (k : ℕ) (w : List ℕ) : Prop :=
  ∃ x t, w = x :: t ∧ x < k ∧ NoPairSuffix k none t

/-- `afterLarge` is reused as a phase that requires one medium before
entering the empty waiting slot; no initial large label is counted here. -/
theorem run_e8_iff (k : ℕ) (w : List ℕ) : run k afterLarge w = true ↔ E8 k w := by
  cases w with
  | nil => simp [run, terminal, E8]
  | cons x t => by_cases h : x < k <;> simp [run, advance, E8, h, run_wait_iff]

/-- Rank-interleaved scan of the available labels with an extra marker for
the waiting medium, if any. Markers are never possible next arrivals. -/
inductive Kind where
  | medium | large | waiting
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

instance : LawfulBEq Kind where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h
  rfl := by intro a; cases a <;> rfl

open Kind

structure Pick (α : Type) where
  pre : List α
  pick : α
  post : List α
  deriving Inhabited

private def Pick.map (f : α → β) (z : Pick α) : Pick β := ⟨z.pre.map f, f z.pick, z.post.map f⟩

private def Pick.push (x : α) (z : Pick α) : Pick α := ⟨x :: z.pre, z.pick, z.post⟩

/-- Every position is listed, keeping multiplicity even for equal kinds. -/
def picks : List α → List (Pick α)
  | [] => []
  | x :: xs => ⟨[], x, xs⟩ :: (picks xs).map (Pick.push x)

private theorem picks_map (f : α → β) (a : List α) :
    picks (a.map f) = (picks a).map (Pick.map f) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [picks, ih, List.map_map, Function.comp_def, Pick.map, Pick.push]

private theorem picks_pick (a : List α) : (picks a).map Pick.pick = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => simpa [picks, List.map_map, Function.comp_def, Pick.push] using congrArg (x :: ·) ih

private theorem picks_split {a : List α} {z : Pick α} (h : z ∈ picks a) :
    a = z.pre ++ z.pick :: z.post := by
  induction a generalizing z with
  | nil => simp [picks] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst z; rfl
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact congrArg (x :: ·) (ih hv)

/-- Compressed transition. A large arrival fits the waiting medium precisely
when that marker precedes it in the rank-interleaved sequence. -/
def next (z : Pick Kind) : Option (List Kind) :=
  match z.pick with
  | waiting => none
  | medium =>
    if waiting ∈ z.pre ++ z.post then
      some ((z.pre ++ z.post).filter (· != waiting))
    else some (z.pre ++ waiting :: z.post)
  | large => if waiting ∈ z.pre then none else some (z.pre ++ z.post)

def stepValue (F : List Kind → ℕ) (z : Pick Kind) : ℕ := (next z).elim 0 F

/-- Fuel counts future arrivals, not markers. The sorted colour sequence is
the state; distinct original labels may give the same next state. -/
def compact : ℕ → List Kind → ℕ
  | 0, _ => 1
  | n+1, a => ((picks a).map (stepValue (compact n))).sum

/-- The first E8 letter must be medium, and does not leave a waiting marker. -/
def firstValue (F : List Kind → ℕ) (z : Pick Kind) : ℕ :=
  if z.pick = medium then F (z.pre ++ z.post) else 0

def firstCount (n : ℕ) (a : List Kind) : ℕ := ((picks a).map (firstValue (compact n))).sum

private def tag (k : ℕ) (w : Option ℕ) (x : ℕ) : Kind :=
  if some x = w then waiting else if x < k then medium else large

private def rank (k x : ℕ) : ℕ := if x < k then 2*x else 2*(x-k)+1

private def Invariant (k : ℕ) (w : Option ℕ) (a : List ℕ) : Prop :=
  a.Pairwise (fun x y => rank k x < rank k y) ∧ (∀ m ∈ w, m ∈ a ∧ m < k)

private def available (w : Option ℕ) (a : List ℕ) : List ℕ :=
  a.filter (fun x => decide (some x ≠ w))

private theorem tag_waiting {k : ℕ} {w : Option ℕ} {x : ℕ} :
    tag k w x = waiting ↔ some x = w := by
  by_cases hx : some x = w <;> by_cases h : x < k <;> simp [tag, hx, h]

private theorem marker_mem (k m : ℕ) (a : List ℕ) :
    waiting ∈ a.map (tag k (some m)) ↔ m ∈ a := by simp [List.mem_map, tag_waiting]

private theorem invariant_nodup {k : ℕ} {w : Option ℕ} {a : List ℕ} (h : Invariant k w a) : a.Nodup :=
  h.1.imp (fun hxy he => by subst he; exact (lt_irrefl _) hxy)

private theorem erase_pick {p s : List ℕ} {x : ℕ} (h : (p ++ x :: s).Nodup) :
    (p ++ x :: s).erase x = p ++ s := by
  have hp : x ∉ p := fun hp => (List.nodup_append.mp h).2.2 x hp x (by simp) rfl
  rw [List.erase_append_right _ hp, List.erase_cons_head]

private theorem available_some (m : ℕ) (a : List ℕ) (h : a.Nodup) :
    available (some m) a = a.erase m := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hx := (List.nodup_cons.mp h).1
    have ht := (List.nodup_cons.mp h).2
    by_cases he : x = m
    · subst x
      have ha : ∀ y ∈ xs, y ≠ m := fun y hy hh => hx (hh ▸ hy)
      simpa [available] using ha
    · simp [available, he, ← ih ht]

@[simp] private theorem available_none (a : List ℕ) : available none a = a := by simp [available]

private theorem drop_marker (k m : ℕ) (a : List ℕ) :
    ((a.map (tag k (some m))).filter (· != waiting)) = (available (some m) a).map (tag k none) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [available] at ih
    have hM : (medium != waiting) = true := by decide
    have hL : (large != waiting) = true := by decide
    by_cases he : x = m
    · subst x
      simp [available, tag, ih]
    · by_cases hm : x < k <;> simp [available, tag, he, hm, hM, hL, ih]

private theorem sum_filter_if (p : ℕ → Bool) (f : ℕ → ℕ) (a : List ℕ) :
    ((a.filter p).map f).sum = (a.map (fun x => if p x then f x else 0)).sum := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

/-- For a large candidate, a marked medium precedes it precisely when it
fits. The other direction uses that the marker is still in the sequence. -/
private theorem before_fit {k m x : ℕ} {p s : List ℕ} (hx : k ≤ x)
    (h : Invariant k (some m) (p ++ x :: s)) : m ∈ p ↔ m ≤ x-k := by
  have hm := h.2 m (by simp)
  have hp := (List.pairwise_append.mp h.1).2.2
  have hs := (List.pairwise_cons.mp (List.pairwise_append.mp h.1).2.1).1
  have he : ¬ x < k := Nat.not_lt.mpr hx
  constructor
  · intro hb
    have hh := hp m hb x (by simp)
    simp [rank, hm.2, he] at hh
    omega
  · intro hf
    rcases List.mem_append.mp hm.1 with hp' | ht
    · exact hp'
    · rcases List.mem_cons.mp ht with hh | hh
      · omega
      · have hh' := hs m hh
        simp [rank, hm.2, he] at hh'
        omega

private theorem map_tag_other (k x : ℕ) (a : List ℕ) (h : x ∉ a) :
    a.map (tag k none) = a.map (tag k (some x)) := by
  apply List.map_congr_left
  intro y hy
  have hne : y ≠ x := fun he => h (he ▸ hy)
  simp [tag, hne]

private theorem no_marker (k : ℕ) (a : List ℕ) : waiting ∉ a.map (tag k none) := by
  simp [List.mem_map, tag_waiting]

private theorem erase_available (w : Option ℕ) (a : List ℕ) (x : ℕ) :
    (available w a).erase x = available w (a.erase x) := by
  exact List.erase_filter

private theorem step_sound (k n : ℕ)
    (ih : ∀ w a, Invariant k w a → compact n (a.map (tag k w)) = count k n (wait w) (available w a))
    (w : Option ℕ) (p : List ℕ) (x : ℕ) (s : List ℕ) (h : Invariant k w (p ++ x :: s)) :
    stepValue (compact n) ((Pick.mk p x s).map (tag k w)) =
      if some x ≠ w then branch k (count k n) (wait w) (available w (p ++ x :: s)) x else 0 := by
  have hn := invariant_nodup h
  have he := erase_pick hn
  have hp : x ∉ p := fun hh => (List.nodup_append.mp hn).2.2 x hh x (by simp) rfl
  have hr : x ∉ s := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have ho : (p ++ s).Pairwise (fun i j => rank k i < rank k j) := he ▸ h.1.erase x
  cases w with
  | none =>
    by_cases hx : x < k
    · have hs : Invariant k (some x) (p ++ x :: s) := ⟨h.1, by simp [hx]⟩
      have hc := ih _ _ hs
      rw [available_some x _ hn] at hc
      simp only [List.map_append, List.map_cons] at hc
      rw [tag_waiting.mpr rfl] at hc
      simp only [stepValue, Pick.map, next, tag, Option.some_ne_none, if_false, hx, if_true,
        branch, advance, Option.isNone_none, Option.elim_some, available_none]
      have hw : waiting ∉ p.map (tag k none) ++ s.map (tag k none) := by
        simpa only [← List.map_append] using no_marker k (p ++ s)
      rw [if_neg hw, Option.elim_some, map_tag_other k x p hp, map_tag_other k x s hr]
      exact hc
    · have hc := ih none (p++s) ⟨ho, by simp⟩
      simp only [stepValue, Pick.map, next, tag, Option.some_ne_none, if_false, hx,
        branch, advance, Option.elim_some, available_none]
      rw [if_neg (no_marker k p), Option.elim_some, ← List.map_append, he]
      simpa using hc
  | some m =>
    by_cases heq : x = m
    · subst m
      simp [stepValue, Pick.map, next, tag]
    · have hxm : some x ≠ some m := fun hh => heq (Option.some.inj hh)
      have hmem : m ∈ p++s := by
        have hm := (h.2 m (by simp)).1
        simpa [List.mem_append, Ne.symm heq] using hm
      by_cases hx : x < k
      · have hc := ih none (available (some m) (p++s)) ⟨ho.filter _, by simp⟩
        simp only [available_none] at hc
        simp only [stepValue, Pick.map, next, tag, hxm, if_false, hx, if_true, branch,
          advance, Option.isNone_some, Bool.false_eq_true, Option.elim_some, erase_available, he]
        have hw : waiting ∈ p.map (tag k (some m)) ++ s.map (tag k (some m)) := by
          rw [← List.map_append, marker_mem]
          exact hmem
        rw [if_pos hw, Option.elim_some, ← List.map_append, drop_marker]
        simpa only [if_pos hxm] using hc
      · have hb := before_fit (Nat.le_of_not_gt hx) h
        have hm : Invariant k (some m) (p++s) := ⟨ho, by
          intro y hy
          simp at hy
          subst y
          exact ⟨hmem, (h.2 m (by simp)).2⟩⟩
        have hc := ih _ _ hm
        simp only [stepValue, Pick.map, next, tag, hxm, if_false, hx, branch, advance,
          erase_available, he]
        change (if waiting ∈ p.map (tag k (some m)) then none else
          some (p.map (tag k (some m)) ++ s.map (tag k (some m)))).elim 0 (compact n) = _
        by_cases hf : m ≤ x-k
        · have hw := (marker_mem k m p).mpr (hb.mpr hf)
          simp [hw, hf, hxm]
        · have hw : waiting ∉ p.map (tag k (some m)) := fun hh => hf (hb.mp ((marker_mem k m p).mp hh))
          simp [hw, hf, hxm, ← List.map_append, hc]

/-- Soundness of the compressed waiting-slot count for any ordered,
well-formed labelled state. The proof explicitly preserves multiplicity
when labels have the same colour. -/
theorem compact_eq_count (k n : ℕ) (w : Option ℕ) (a : List ℕ) (h : Invariant k w a) :
    compact n (a.map (tag k w)) = count k n (wait w) (available w a) := by
  induction n generalizing w a with
  | zero => rfl
  | succ n ih =>
    rw [compact, count, picks_map, List.map_map, available, sum_filter_if]
    conv_rhs => rw [← picks_pick a, List.map_map]
    congr 1
    apply List.map_congr_left
    intro z hz
    obtain ⟨p,x,s⟩ := z
    have he := picks_split hz
    subst a
    simpa only [picks_pick, Function.comp_apply, decide_eq_true_eq] using step_sound k n ih w p x s h

private theorem first_eq_count (k n : ℕ) (a : List ℕ) (h : Invariant k none a) :
    firstCount n (a.map (tag k none)) = count k (n+1) afterLarge a := by
  rw [firstCount, count, picks_map, List.map_map]
  conv_rhs => rw [← picks_pick a, List.map_map]
  congr 1
  apply List.map_congr_left
  intro z hz
  obtain ⟨p,x,s⟩ := z
  have he := picks_split hz
  subst a
  have herase := erase_pick (invariant_nodup h)
  have h' : Invariant k none (p++s) := ⟨herase ▸ h.1.erase x, by simp⟩
  by_cases hx : x < k
  · simp [firstValue, Pick.map, tag, hx, branch, advance, picks_pick,
      herase, ← List.map_append, compact_eq_count k n none _ h']
  · simp [firstValue, Pick.map, tag, hx, branch, advance]

def e8Count (k : ℕ) : ℕ := count k (2*k) afterLarge (List.range (2*k))

def e8Rate (k : ℕ) : ℚ := (e8Count k : ℚ) / (Nat.factorial (2*k) : ℚ)

theorem e8Count_eq_filtered (k : ℕ) :
    e8Count k = (((List.range (2*k)).permutations).filter (run k afterLarge)).length := by
  unfold e8Count
  simpa using count_eq_permutations k afterLarge (List.range (2*k)) List.nodup_range

/-- The normalized count is the expectation on uniform labelled orders;
`run_e8_iff` identifies the indicator with the frozen predicate. -/
theorem e8Rate_eq_uniform (k : ℕ) : e8Rate k = 𝔼 π : Equiv.Perm (Fin (2*k)),
    (if run k afterLarge (labelledWord π) then 1 else 0 : ℚ) := by
  classical
  let ws := (List.range (2*k)).permutations
  let f (w : List ℕ) : ℚ := if run k afterLarge w then 1 else 0
  have he : (∑ w ∈ ws.toFinset, f w) = ∑ π : Equiv.Perm (Fin (2*k)), f (labelledWord π) := by
    rw [← permWord_finset, Finset.sum_map]
    rfl
  rw [e8Rate, e8Count_eq_filtered, Fintype.expect_eq_sum_div_card, Fintype.card_perm, Fintype.card_fin]
  change _ / _ = (∑ π : Equiv.Perm (Fin (2*k)), f (labelledWord π)) / _
  rw [← he]
  unfold f
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← List.toFinset_filter ws (run k afterLarge),
    List.toFinset_card_of_nodup ((List.nodup_permutations _ List.nodup_range).filter _)]

private def layout8 : List ℕ := [0,8,1,9,2,10,3,11,4,12,5,13,6,14,7,15]

def colours8 : List Kind := [medium,large,medium,large,medium,large,medium,large,
  medium,large,medium,large,medium,large,medium,large]

theorem e8Count_eq_compact : e8Count 8 = firstCount 15 colours8 := by
  have hperm : layout8.Perm (List.range 16) := by decide
  have hinv : Invariant 8 none layout8 := by
    change layout8.Pairwise (fun x y => rank 8 x < rank 8 y) ∧ (∀ m ∈ (none : Option ℕ), _)
    exact ⟨by decide, by simp⟩
  have hn : layout8.Nodup := invariant_nodup hinv
  have ht : layout8.map (tag 8 none) = colours8 := by decide
  rw [e8Count_eq_filtered, ← ((hperm.permutations).filter (run 8 afterLarge)).length_eq,
    ← count_eq_permutations _ _ _ hn]
  exact (first_eq_count 8 15 layout8 hinv).symm.trans (congrArg (firstCount 15) ht)

end BFAbsolute.Head.NumericsFull.Eight
