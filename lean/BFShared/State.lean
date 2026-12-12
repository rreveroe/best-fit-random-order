import BFShared.Run
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace BFShared

private theorem idxOf_le_iff_of_pairwise {α : Type*} [LinearOrder α] {l : List α}
    (h : l.Pairwise (· < ·)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) :
    l.idxOf a ≤ l.idxOf b ↔ a ≤ b := by
  have hmono {c d : α} (hc : c ∈ l) (hd : d ∈ l) (hlt : l.idxOf c < l.idxOf d) : c < d := by
    have hci := List.idxOf_lt_length_iff.mpr hc
    have hdi := List.idxOf_lt_length_iff.mpr hd
    simpa only [List.getElem_idxOf hci, List.getElem_idxOf hdi] using
      List.pairwise_iff_getElem.mp h (l.idxOf c) (l.idxOf d) hci hdi hlt
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hmono ha hb hlt).le
    · exact ((List.idxOf_inj ha hb).mp heq).le
  · intro hle
    exact le_of_not_gt fun hlt => (not_lt_of_ge hle) (hmono hb ha hlt)

theorem target_eq_some_iff (s : State) (x : ℝ) (i : Fin s.length) :
    target s x = some i ↔
      s.get i + x ≤ 1 ∧
      (∀ j : Fin s.length, s.get j + x ≤ 1 → s.get j ≤ s.get i) ∧
      (∀ j : Fin s.length, s.get j + x ≤ 1 → s.get j = s.get i → i ≤ j) := by
  let l := (List.finRange s.length).filter (fun j => decide (s.get j + x ≤ 1))
  have hlist : l.Pairwise (· < ·) := (List.pairwise_lt_finRange s.length).filter _
  have hmem (j : Fin s.length) : j ∈ l ↔ s.get j + x ≤ 1 := by simp [l]
  change l.argmax s.get = some i ↔ _
  rw [List.argmax_eq_some_iff]
  constructor
  · rintro ⟨hi, hmax, hfirst⟩
    refine ⟨(hmem i).mp hi, fun j hj => hmax j ((hmem j).mpr hj), ?_⟩
    intro j hj heq
    have hj' := (hmem j).mpr hj
    exact (idxOf_le_iff_of_pairwise hlist hi hj').mp (hfirst j hj' heq.ge)
  · rintro ⟨hi, hmax, hfirst⟩
    have hi' := (hmem i).mpr hi
    refine ⟨hi', fun j hj => hmax j ((hmem j).mp hj), ?_⟩
    intro j hj hle
    have hj' := (hmem j).mp hj
    exact (idxOf_le_iff_of_pairwise hlist hi' hj).mpr (hfirst j hj' (le_antisymm (hmax j hj') hle))

/-- SH-STEP: refusal, maximality and first-tie behavior, together with the state update. -/
theorem step_spec (s : State) (x : ℝ) :
    (target s x = none → (∀ i : Fin s.length, 1 < s.get i + x) ∧ step s x = s ++ [x]) ∧
    (∀ i : Fin s.length, target s x = some i → s.get i + x ≤ 1 ∧
      (∀ j : Fin s.length, s.get j + x ≤ 1 → s.get j ≤ s.get i) ∧
      (∀ j : Fin s.length, s.get j + x ≤ 1 → s.get j = s.get i → i ≤ j) ∧
      step s x = s.set i.val (s.get i + x)) := by
  refine ⟨fun h => ⟨(target_eq_none_iff s x).mp h, by simp [step, h]⟩, ?_⟩
  intro i h
  obtain ⟨hf, hm, ht⟩ := (target_eq_some_iff s x i).mp h
  exact ⟨hf, hm, ht, by simp [step, h]⟩

/-- SH-APPEND: retain the actual state at the boundary between the two words. -/
theorem runFrom_append (s : State) (xs ys : List ℝ) :
    runFrom s (xs ++ ys) = runFrom (runFrom s xs) ys := List.foldl_append

theorem stateAfter_succ (I : Instance) (π : Order I) (j : Fin I.n) :
    stateAfter I π (j.val + 1) = step (stateAfter I π j.val) (I.size (π j)) := by
  have hj : j.val < (word I π).length := by simp [word]
  have he : (word I π)[j.val] = π j := by simp [word, List.getElem_ofFn]
  rw [stateAfter, List.take_succ_eq_append_getElem hj, he, List.map_append, runFrom_append]
  rfl

theorem length_le_step (s : State) (x : ℝ) : s.length ≤ (step s x).length := by
  cases ht : target s x <;> simp [step, ht]

/-- The old index is still an index after the step, followed in opening order. -/
theorem load_le_step (s : State) (x : ℝ) (hx : 0 ≤ x) (i : Fin s.length) :
    s.get i ≤ (step s x).get (i.castLE (length_le_step s x)) := by
  cases ht : target s x with
  | none => simp [step, ht, List.get_eq_getElem, List.getElem_append_left i.isLt]
  | some j =>
    by_cases he : j.val = i.val
    · have hji : j = i := Fin.ext he
      subst j
      simpa [step, ht, List.get_eq_getElem] using le_add_of_nonneg_right (a := s.get i) hx
    · simp [step, ht, List.get_eq_getElem, List.getElem_set_ne he]

theorem destAt_lt (I : Instance) (π : Order I) (j : Fin I.n) :
    destAt I π j < (stateAfter I π (j.val + 1)).length := by
  rw [stateAfter_succ]
  let s := stateAfter I π j.val
  let x := I.size (π j)
  change ((target s x).map Fin.val).getD s.length < (step s x).length
  cases ht : target s x with
  | none => simp [step, ht]
  | some i => simp [step, ht]

private theorem sum_set_add (s : State) (i : Nat) (h : i < s.length) (x : ℝ) :
    (s.set i (s[i] + x)).sum = s.sum + x := by
  induction s generalizing i with
  | nil => simp at h
  | cons y s ih =>
    cases i with
    | zero => simp [add_right_comm]
    | succ i =>
      have hi : i < s.length := by simpa using h
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.sum_cons, ih i hi, add_assoc]

theorem sum_step (s : State) (x : ℝ) : (step s x).sum = s.sum + x := by
  cases ht : target s x with
  | none => simp [step, ht, List.sum_append]
  | some i => simpa [step, ht, List.get_eq_getElem] using sum_set_add s i.val i.isLt x

private theorem step_bounds (s : State) (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ 1) : ∀ a ∈ step s x, 0 < a ∧ a ≤ 1 := by
  cases ht : target s x with
  | none =>
    intro a ha
    simp only [step, ht, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hs a ha
    · exact ⟨hx, hx'⟩
  | some i =>
    intro a ha
    rw [step, ht] at ha
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    have hj' : j < s.length := by simpa using hj
    rw [List.getElem_set]
    split
    · exact ⟨add_pos (hs _ (List.get_mem _ _)).1 hx, ((target_eq_some_iff s x i).mp ht).1⟩
    · exact hs _ (List.getElem_mem hj')

private theorem runFrom_invariant (s : State) (xs : List ℝ)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ 1) (hxs : ∀ x ∈ xs, 0 < x ∧ x ≤ 1) :
    (∀ a ∈ runFrom s xs, 0 < a ∧ a ≤ 1) ∧ (runFrom s xs).sum = s.sum + xs.sum := by
  induction xs generalizing s with
  | nil => simpa [runFrom] using hs
  | cons x xs ih =>
    obtain ⟨hx, hx'⟩ := hxs x (by simp)
    obtain ⟨hgood, hsum⟩ := ih (step s x) (step_bounds s x hx hx' hs)
      (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
    change (∀ a ∈ runFrom (step s x) xs, 0 < a ∧ a ≤ 1) ∧
      (runFrom (step s x) xs).sum = s.sum + (x :: xs).sum
    exact ⟨hgood, by rw [hsum, sum_step, List.sum_cons, add_assoc]⟩

/-- SH-STATE: all actual bins have positive load at most one and all read volume is conserved. -/
theorem prefix_invariant (I : Instance) (π : Order I) (t : ℕ) :
    (∀ a ∈ stateAfter I π t, 0 < a ∧ a ≤ 1) ∧
    (stateAfter I π t).sum = (((word I π).take t).map I.size).sum := by
  have h := runFrom_invariant [] (((word I π).take t).map I.size) (by simp)
    (fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨I.size_pos i, I.size_le_one i⟩)
  simpa [stateAfter] using h

end BFShared
