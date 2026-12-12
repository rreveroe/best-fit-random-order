import BFAbsolute.Head.DosaSgallTrace
import Mathlib.Data.List.Perm.Basic

/-! Exact replay tools for the two observations preceding Dósa–Sgall Lemma 4.1.
Load-multiset equivalence does not assert preservation of labelled destinations;
erasing one bin additionally preserves the relative order of the other bins. -/

namespace BFAbsolute.DosaSgall

open BFShared

/-- Maximal fitting loads, rather than their indices, determine the new load
multiset. This holds even when the two states use different tie orders. -/
theorem step_perm_of_perm {s t : State} (h : s.Perm t) (x : ℝ) :
    (step s x).Perm (step t x) := by
  unfold step
  cases hs : target s x with
  | none =>
    have ht : target t x = none := (target_eq_none_iff _ _).mpr (fun i => by
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (h.mem_iff.mpr (List.get_mem t i))
      rw [← hj]
      exact (target_eq_none_iff _ _).mp hs j)
    rw [ht]
    exact h.append_right _
  | some i =>
    have hsi := (target_eq_some_iff _ _ _).mp hs
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (h.mem_iff.mp (List.get_mem s i))
    cases ht : target t x with
    | none =>
      have hn := (target_eq_none_iff _ _).mp ht k
      rw [hk] at hn
      exact ((not_lt_of_ge hsi.1) hn).elim
    | some j =>
      have htj := (target_eq_some_iff _ _ _).mp ht
      obtain ⟨l, hl⟩ := List.mem_iff_get.mp (h.mem_iff.mpr (List.get_mem t j))
      have hload : s.get i = t.get j := le_antisymm
        (by rw [← hk]; exact htj.2.1 k (hk.symm ▸ hsi.1))
        (by rw [← hl]; exact hsi.2.1 l (hl.symm ▸ htj.1))
      have heq : s[i.val]? = t[j.val]? := by
        simpa [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt,
          ← List.get_eq_getElem] using hload
      have herase := h.eraseIdx_of_getElem?_eq heq
      refine (List.set_perm_cons_eraseIdx i.isLt _).trans ?_
      rw [hload]
      exact (herase.cons _).trans (List.set_perm_cons_eraseIdx j.isLt _).symm

/-- The second replay observation before Lemma 4.1: a common suffix sends
states with equal load multisets to states with equal load multisets. -/
theorem runFrom_perm_of_perm {s t : State} (h : s.Perm t) (xs : List ℝ) :
    (runFrom s xs).Perm (runFrom t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons x xs ih => exact ih (step_perm_of_perm h x)

/-- Bin rank after deleting the opening-order coordinate `r`, on a surviving
index. At an opening, the old index is the length before that step. -/
def eraseRank (r i : ℕ) : ℕ := if r < i then i - 1 else i

private def liftRank (r i : ℕ) : ℕ := if i < r then i else i + 1

private theorem lift_eraseRank {r i : ℕ} (hne : i ≠ r) :
    liftRank r (eraseRank r i) = i := by
  unfold eraseRank liftRank
  split <;> split <;> omega

private theorem liftRank_mono (r : ℕ) : StrictMono (liftRank r) := by
  intro i j h
  change i < j at h
  unfold liftRank
  split <;> split <;> omega

private theorem liftRank_lt (s : State) (r : ℕ) (k : Fin (s.eraseIdx r).length) :
    liftRank r k.val < s.length := by
  have h : k.val < (if r < s.length then s.length - 1 else s.length) := by
    simpa only [List.length_eraseIdx] using k.isLt
  unfold liftRank
  split at h <;> split <;> omega

private theorem eraseRank_lt (s : State) (r : ℕ) (i : Fin s.length) (hne : i.val ≠ r) :
    eraseRank r i.val < (s.eraseIdx r).length := by
  have hi := i.isLt
  rw [List.length_eraseIdx]
  unfold eraseRank
  split <;> split <;> omega

private theorem get_eraseIdx_liftRank (s : State) (r : ℕ) (k : Fin (s.eraseIdx r).length) :
    (s.eraseIdx r).get k = s.get ⟨liftRank r k.val, liftRank_lt s r k⟩ := by
  simp only [List.get_eq_getElem, List.getElem_eraseIdx, liftRank]
  split <;> simp_all

private theorem target_eraseIdx_some (s : State) (x : ℝ) (r : ℕ) (i : Fin s.length)
    (ht : target s x = some i) (hne : i.val ≠ r) :
    target (s.eraseIdx r) x = some ⟨eraseRank r i.val, eraseRank_lt s r i hne⟩ := by
  let k : Fin (s.eraseIdx r).length := ⟨eraseRank r i.val, eraseRank_lt s r i hne⟩
  let L (j : Fin (s.eraseIdx r).length) : Fin s.length := ⟨liftRank r j.val, liftRank_lt s r j⟩
  have hk : L k = i := Fin.ext (lift_eraseRank hne)
  have he (j : Fin (s.eraseIdx r).length) : (s.eraseIdx r).get j = s.get (L j) :=
    get_eraseIdx_liftRank s r j
  obtain ⟨hfit, hmax, hfirst⟩ := (target_eq_some_iff _ _ _).mp ht
  apply (target_eq_some_iff _ _ k).mpr
  refine ⟨by rwa [he, hk], ?_, ?_⟩
  · intro j hj
    rw [he] at hj
    rw [he, he, hk]
    exact hmax (L j) hj
  · intro j hj hEq
    rw [he] at hj
    rw [he, he, hk] at hEq
    have hle : L k ≤ L j := by rw [hk]; exact hfirst (L j) hj hEq
    exact (liftRank_mono r).le_iff_le.mp hle

private theorem target_eraseIdx_none (s : State) (x : ℝ) (r : ℕ) (ht : target s x = none) :
    target (s.eraseIdx r) x = none := by
  apply (target_eq_none_iff _ _).mpr
  intro i
  rw [get_eraseIdx_liftRank]
  exact (target_eq_none_iff _ _).mp ht _

/-- A new arrival opens a bin after deleting coordinate `r` if every original
coordinate other than `r` strictly rejects it. -/
theorem target_none_eraseIdx_of_survivor_refusal (s : State) (x : ℝ) (r : ℕ)
    (h : ∀ i : Fin s.length, i.val ≠ r → 1 < s.get i + x) :
    target (s.eraseIdx r) x = none := by
  apply (target_eq_none_iff _ _).mpr
  intro i
  rw [get_eraseIdx_liftRank]
  apply h
  change liftRank r i.val ≠ r
  unfold liftRank
  split <;> omega

/-- One-step deletion simulation, including the skipped opener at rank `r`.
If a receipt survives then its destination is compressed without changing
its relative priority, even in an exact load tie. -/
theorem step_eraseIdx_replay (s : State) (x : ℝ) (r : ℕ) :
    (if targetIndex s x = r then s.eraseIdx r else step (s.eraseIdx r) x) = (step s x).eraseIdx r ∧
    (targetIndex s x ≠ r → targetIndex (s.eraseIdx r) x = eraseRank r (targetIndex s x)) := by
  cases h : target s x with
  | none =>
    have he := target_eraseIdx_none s x r h
    simp only [targetIndex, step, h, he, Option.map_none, Option.getD_none]
    refine ⟨?_, ?_⟩
    · by_cases hr : r < s.length
      · rw [if_neg (by omega), List.eraseIdx_append_of_lt_length hr]
      · rw [List.eraseIdx_append_of_length_le (by omega), List.eraseIdx_of_length_le (by omega)]
        by_cases heq : s.length = r
        · simp [heq]
        · rw [if_neg heq, List.eraseIdx_of_length_le (by simp; omega)]
    · intro _
      rw [List.length_eraseIdx, eraseRank]
  | some i =>
    by_cases hi : i.val = r
    · subst r
      simp [targetIndex, h, step, List.eraseIdx_set_eq]
    · have he := target_eraseIdx_some s x r i h hi
      simp only [targetIndex, step, h, he, Option.map_some, Option.getD_some, if_neg hi]
      have hget : (s.eraseIdx r).get ⟨eraseRank r i.val, eraseRank_lt s r i hi⟩ = s.get i := by
        rw [get_eraseIdx_liftRank]
        congr 1
        exact Fin.ext (lift_eraseRank hi)
      rw [hget]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · simp [List.eraseIdx_set_gt hlt, eraseRank, show ¬ r < i.val by omega]
      · simp [List.eraseIdx_set_lt hgt, eraseRank, hgt]

/-- An ordered word tagged with the original, not compressed, destination. -/
noncomputable def taggedRun {α : Type*} (size : α → ℝ) (s : State) : List α → List (α × ℕ)
  | [] => []
  | a :: l => (a, targetIndex s (size a)) :: taggedRun size (step s (size a)) l

/-- Erasing one final fiber keeps the order of all other labelled arrivals. -/
def survivingWord {α : Type*} (r : ℕ) (tagged : List (α × ℕ)) : List α :=
  tagged.filterMap fun (a, i) => if i = r then none else some a

/-- The expected labelled trace after erasing one bin and compressing ranks. -/
def survivingTags {α : Type*} (r : ℕ) (tagged : List (α × ℕ)) : List (α × ℕ) :=
  tagged.filterMap fun (a, i) => if i = r then none else some (a, eraseRank r i)

/-- The first replay observation before Lemma 4.1, in opening-order form.
The selected index may be opened during the word; both its opener and all
its later receipts are skipped. The conclusion gives the exact tags of the
surviving arrivals, not just the final number or multiset of bins. -/
theorem replay_after_erase {α : Type*} (size : α → ℝ) (s : State) (l : List α) (r : ℕ) :
    runFrom (s.eraseIdx r) ((survivingWord r (taggedRun size s l)).map size) =
      (runFrom s (l.map size)).eraseIdx r ∧
    taggedRun size (s.eraseIdx r) (survivingWord r (taggedRun size s l)) =
      survivingTags r (taggedRun size s l) := by
  induction l generalizing s with
  | nil => simp [taggedRun, survivingWord, survivingTags, runFrom]
  | cons a l ih =>
    obtain ⟨hs, hd⟩ := step_eraseIdx_replay s (size a) r
    by_cases h : targetIndex s (size a) = r
    · rw [if_pos h] at hs
      simpa [taggedRun, survivingWord, survivingTags, h, runFrom, ← hs] using ih (step s (size a))
    · rw [if_neg h] at hs
      simpa [taggedRun, survivingWord, survivingTags, h, runFrom, ← hs, hd h] using ih (step s (size a))

@[simp] theorem taggedRun_length {α : Type*} (size : α → ℝ) (s : State) (l : List α) :
    (taggedRun size s l).length = l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [taggedRun, ih]

theorem getElem_taggedRun {α : Type*} (size : α → ℝ) (s : State) (l : List α)
    (n : ℕ) (hn : n < l.length) :
    (taggedRun size s l)[n]'(by simpa using hn) =
      (l[n], targetIndex (runFrom s ((l.take n).map size)) (size l[n])) := by
  induction l generalizing n s with
  | nil => simp at hn
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have ht : n < l.length := by simpa using hn
      exact ih (step s (size a)) n ht

/-- The labelled tape records precisely `destAt` on the original order. -/
theorem taggedRun_word (I : Instance) (π : Order I) :
    taggedRun I.size [] (word I π) = List.ofFn (fun j => (π j, destAt I π j)) := by
  apply List.ext_getElem
  · simp [word]
  · intro n h₁ h₂
    have hn : n < (word I π).length := by simpa using h₁
    rw [getElem_taggedRun I.size [] (word I π) n hn]
    have hj : n < I.n := by simpa [word] using hn
    let j : Fin I.n := ⟨n, hj⟩
    have hw : (word I π)[n] = π j := by simp [word, j, List.getElem_ofFn]
    rw [hw, List.getElem_ofFn]
    rfl

/-- Keep only arrivals whose actual final destination differs from `r`.
The deleted projection may be empty, so it need not itself form an `Instance`. -/
noncomputable def eraseFinalFiberWord (I : Instance) (π : Order I) (r : Fin (bins I π)) :
    List (Label I) := survivingWord r.val (List.ofFn (fun j => (π j, destAt I π j)))

/-- Exact labelled final-fiber deletion, preserving arrival order and the
compressed opening-order ranks of all remaining receipts. -/
theorem replay_after_erase_finalFiber (I : Instance) (π : Order I) (r : Fin (bins I π)) :
    runFrom [] ((eraseFinalFiberWord I π r).map I.size) = (stateAfter I π I.n).eraseIdx r.val ∧
    taggedRun I.size [] (eraseFinalFiberWord I π r) =
      survivingTags r.val (List.ofFn (fun j => (π j, destAt I π j))) := by
  have ht : (word I π).take I.n = word I π := List.take_of_length_le (by simp [word])
  simpa [stateAfter, ht, taggedRun_word, eraseFinalFiberWord] using
    replay_after_erase I.size [] (word I π) r.val

/-- Removing the final fiber removes exactly one bin, even if it was the last
or only bin. -/
theorem bins_after_erase_finalFiber (I : Instance) (π : Order I) (r : Fin (bins I π)) :
    (runFrom [] ((eraseFinalFiberWord I π r).map I.size)).length = bins I π - 1 := by
  have hr : r.val < (stateAfter I π I.n).length := r.isLt
  rw [(replay_after_erase_finalFiber I π r).1, List.length_eraseIdx, if_pos hr]
  rfl

end BFAbsolute.DosaSgall
