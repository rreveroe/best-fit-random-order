import BFShared
import Mathlib.Tactic.Linarith

namespace BFAbsolute.Cut

open BFShared

/-- For counting actual receipts, a bin index not yet opened has load zero. -/
noncomputable def load (s : State) (b : ℕ) : ℝ := s[b]?.getD 0

/-- Arrival positions read by time `t`, in the original item clock. -/
def positions (I : Instance) (t : ℕ) : Finset (Fin I.n) := Finset.univ.filter (fun j => j.val < t)

@[simp] theorem mem_positions {I : Instance} {t : ℕ} {j : Fin I.n} :
    j ∈ positions I t ↔ j.val < t := by simp [positions]

theorem positions_succ (I : Instance) (j : Fin I.n) :
    positions I (j.val + 1) = insert j (positions I j.val) := by
  ext i
  simp only [mem_positions, Finset.mem_insert]
  constructor
  · intro h
    by_cases he : i.val = j.val
    · exact Or.inl (Fin.ext he)
    · exact Or.inr (by omega)
  · rintro (rfl | h) <;> omega

theorem load_step (s : State) (x : ℝ) (b : ℕ) :
    load (step s x) b = load s b +
      if b = ((target s x).map Fin.val).getD s.length then x else 0 := by
  cases ht : target s x with
  | some i =>
    by_cases hb : b = i.val
    · subst b
      simp [load, step, ht, List.get_eq_getElem]
    · simp [load, step, ht, hb, List.getElem?_set_ne (Ne.symm hb)]
  | none =>
    simp only [load, step, ht, Option.map_none, Option.getD_none]
    by_cases hlt : b < s.length
    · simp [List.getElem?_append_left hlt, hlt.ne]
    · have hle := Nat.le_of_not_gt hlt
      rw [List.getElem?_append_right hle, List.getElem?_eq_none hle]
      by_cases he : b = s.length
      · simp [he]
      · have hpos : 0 < b - s.length := by omega
        have hnil : ([x] : List ℝ)[b - s.length]? = none := by
          apply List.getElem?_eq_none
          simp
          omega
        simp [hnil, he]

/-- Receipt accounting agrees with actual loads at every prefix. -/
theorem load_eq_receipts (I : Instance) (π : Order I) (b t : ℕ) (ht : t ≤ I.n) :
    load (stateAfter I π t) b = ∑ j ∈ positions I t, if b = destAt I π j then I.size (π j) else 0 := by
  induction t with
  | zero => simp [stateAfter, runFrom, load, positions]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change load (stateAfter I π (j.val + 1)) b = _
    rw [stateAfter_succ, load_step]
    change load (stateAfter I π t) b + (if b = destAt I π j then I.size (π j) else 0) =
      ∑ i ∈ positions I (j.val + 1), if b = destAt I π i then I.size (π i) else 0
    rw [ih (by omega), positions_succ, Finset.sum_insert (by simp)]
    exact add_comm _ _

theorem length_mono_between (I : Instance) (π : Order I) {t u : ℕ} (htu : t ≤ u) (hu : u ≤ I.n) :
    (stateAfter I π t).length ≤ (stateAfter I π u).length := by
  induction u generalizing t with
  | zero => simp [Nat.eq_zero_of_le_zero htu]
  | succ u ih =>
    by_cases h : t = u + 1
    · subst t; exact le_rfl
    · have htu' : t ≤ u := by omega
      have hu' : u ≤ I.n := by omega
      let j : Fin I.n := ⟨u, by omega⟩
      have hstep := congrArg List.length (stateAfter_succ I π j)
      exact (ih htu' hu').trans (hstep.symm ▸ length_le_step _ _)

/-- Pre-placement load at the actual destination; zero when the bin does not yet exist. -/
noncomputable def preLoad (I : Instance) (π : Order I) (j : Fin I.n) : ℝ :=
  load (stateAfter I π j.val) (destAt I π j)

private def CutEvent (I : Instance) (π : Order I) (q : ℝ) (t : ℕ) : Prop :=
  ∃ j : Fin I.n, j.val + 1 = t ∧ I.size (π j) ≤ q ∧ preLoad I π j ≤ 1 / 2

/-- Cut after the last low-preload unpaid receipt, or at the empty prefix. -/
noncomputable def cutTime (I : Instance) (π : Order I) (q : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (CutEvent I π q) I.n

theorem cutTime_le (I : Instance) (π : Order I) (q : ℝ) : cutTime I π q ≤ I.n := by
  classical
  unfold cutTime
  exact Nat.findGreatest_le _

theorem cutTime_nonempty (I : Instance) (π : Order I) (q : ℝ) (h : cutTime I π q ≠ 0) :
    ∃ j : Fin I.n, j.val + 1 = cutTime I π q ∧ I.size (π j) ≤ q ∧ preLoad I π j ≤ 1 / 2 := by
  classical
  exact Nat.findGreatest_of_ne_zero (P := CutEvent I π q) rfl h

theorem after_cut_no_low_dust (I : Instance) (π : Order I) (q : ℝ) (j : Fin I.n)
    (hj : cutTime I π q ≤ j.val) (h : I.size (π j) ≤ q) : 1 / 2 < preLoad I π j := by
  classical
  apply lt_of_not_ge
  intro hl
  have hgt : cutTime I π q < j.val + 1 := by omega
  apply Nat.findGreatest_is_greatest (P := CutEvent I π q) hgt (by omega : j.val + 1 ≤ I.n)
  exact ⟨j, rfl, h, hl⟩

/-- At a low-preload placement, every other existing bin rejected the item.
Before the step each such bin is strictly fuller if the item goes into an old bin. -/
theorem low_destination_rejected_elsewhere (I : Instance) (π : Order I) (j : Fin I.n)
    (hl : preLoad I π j ≤ 1 / 2) (i : Fin (stateAfter I π j.val).length)
    (hi : i.val ≠ destAt I π j) : 1 < (stateAfter I π j.val).get i + I.size (π j) := by
  let s := stateAfter I π j.val
  let x := I.size (π j)
  change 1 < s.get i + x
  cases ht : target s x with
  | none => exact (target_eq_none_iff s x).mp ht i
  | some b =>
    have hd : destAt I π j = b.val := by
      change ((target s x).map Fin.val).getD s.length = b.val
      simp [ht]
    have hb : s.get b ≤ 1 / 2 := by
      simpa [preLoad, hd, load, s, List.get_eq_getElem, List.getElem?_eq_getElem b.isLt] using hl
    have hm : i ≠ b := fun he => hi ((congrArg Fin.val he).trans hd.symm)
    have hs : 1 < s.get i + s.get b := pair_load_gt_one I π j.val j.isLt.le i b hm
    apply lt_of_not_ge
    intro hf
    have hmax := ((target_eq_some_iff s x b).mp ht).2.1 i hf
    linarith

theorem load_eq_get (s : State) (i : Fin s.length) : load s i.val = s.get i := by
  simp [load, List.get_eq_getElem]

theorem load_eq_zero_of_ge (s : State) {b : ℕ} (hb : s.length ≤ b) : load s b = 0 := by
  simp [load, List.getElem?_eq_none hb]

theorem load_pos_of_lt (I : Instance) (π : Order I) (t b : ℕ) (hb : b < (stateAfter I π t).length) :
    0 < load (stateAfter I π t) b := by
  rw [load_eq_get (stateAfter I π t) ⟨b, hb⟩]
  exact ((prefix_invariant I π t).1 _ (List.get_mem _ _)).1

/-- An arrival into a different bin leaves this bin intact. If this index exists
immediately after the arrival, it also existed before. -/
theorem old_index_of_ne_dest (I : Instance) (π : Order I) (j : Fin I.n) (i : ℕ)
    (h : i < (stateAfter I π (j.val + 1)).length) (hi : i ≠ destAt I π j) :
    i < (stateAfter I π j.val).length := by
  let s := stateAfter I π j.val
  let x := I.size (π j)
  rw [stateAfter_succ] at h
  change i < (step s x).length at h
  change i ≠ ((target s x).map Fin.val).getD s.length at hi
  change i < s.length
  cases ht : target s x with
  | some b => simpa [step, ht] using h
  | none =>
    simp [step, ht] at h
    simp [ht] at hi
    omega

theorem load_succ (I : Instance) (π : Order I) (j : Fin I.n) (b : ℕ) :
    load (stateAfter I π (j.val + 1)) b = load (stateAfter I π j.val) b +
      if b = destAt I π j then I.size (π j) else 0 := by
  rw [stateAfter_succ]
  exact load_step _ _ _

theorem cut_other_load (I : Instance) (π : Order I) (q : ℝ) (j : Fin I.n)
    (hj : j.val + 1 = cutTime I π q) (hd : I.size (π j) ≤ q) (hl : preLoad I π j ≤ 1 / 2)
    (i : Fin (stateAfter I π (cutTime I π q)).length) (hi : i.val ≠ destAt I π j) :
    1 - q < (stateAfter I π (cutTime I π q)).get i := by
  have hnow : i.val < (stateAfter I π (j.val + 1)).length := by rw [hj]; exact i.isLt
  let a : Fin (stateAfter I π j.val).length := ⟨i.val, old_index_of_ne_dest I π j i.val hnow hi⟩
  have h := low_destination_rejected_elsewhere I π j hl a hi
  have he := load_succ I π j i.val
  rw [hj, if_neg hi, add_zero, load_eq_get _ i, load_eq_get _ a] at he
  linarith

end BFAbsolute.Cut
