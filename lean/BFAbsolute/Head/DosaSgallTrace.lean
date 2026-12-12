import BFShared.State
import BFShared.Opt

/-! A finite exact certificate for transferring a labelled Best Fit trace.
The test set uses the original trace only, not the perturbed trace. -/

namespace BFAbsolute.DosaSgall

open BFShared

/-- A sign test records the weak sign in both directions, preserving zero as well. -/
def PreservesSigns (f : ℝ →+ ℝ) (tests : List ℝ) : Prop :=
  ∀ z ∈ tests, (0 ≤ f z ↔ 0 ≤ z) ∧ (f z ≤ 0 ↔ z ≤ 0)

/-- Exact-fit tests and pairwise load comparisons for one incoming item. -/
def stepTests (s : State) (x : ℝ) : List ℝ :=
  (s.map fun l => 1 - (l + x)) ++ s.flatMap (fun a => s.map fun b => b - a)

private theorem fit_iff (f : ℝ →+ ℝ) (hf : f 1 = 1) (s : State) (x : ℝ)
    (ht : PreservesSigns f (stepTests s x)) (i : Fin s.length) :
    f (s.get i) + f x ≤ 1 ↔ s.get i + x ≤ 1 := by
  have hm : 1 - (s.get i + x) ∈ stepTests s x := by
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨s.get i, List.get_mem s i, rfl⟩
  simpa only [map_sub, map_add, hf, sub_nonneg] using (ht _ hm).1

private theorem load_iff (f : ℝ →+ ℝ) (s : State) (x : ℝ)
    (ht : PreservesSigns f (stepTests s x)) (i j : Fin s.length) :
    f (s.get i) ≤ f (s.get j) ↔ s.get i ≤ s.get j := by
  have hm : s.get j - s.get i ∈ stepTests s x := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨s.get i, List.get_mem s i,
      List.mem_map.mpr ⟨s.get j, List.get_mem s j, rfl⟩⟩
  simpa only [map_sub, sub_nonneg] using (ht _ hm).1

/-- Both the first maximizing index and the opening decision are invariant. -/
theorem target_map_of_signs (f : ℝ →+ ℝ) (hf : f 1 = 1) (s : State) (x : ℝ)
    (ht : PreservesSigns f (stepTests s x)) :
    target (s.map f) (f x) = (target s x).map (Fin.cast (by simp)) := by
  let e : Fin s.length ≃ Fin (s.map f).length := finCongr (by simp)
  have he (i : Fin s.length) : (s.map f).get (e i) = f (s.get i) := by
    simp [e, List.get_eq_getElem]
  have hfit (i : Fin s.length) : (s.map f).get (e i) + f x ≤ 1 ↔ s.get i + x ≤ 1 := by
    rw [he]; exact fit_iff f hf s x ht i
  have hle (i j : Fin s.length) : (s.map f).get (e i) ≤ (s.map f).get (e j) ↔ s.get i ≤ s.get j := by
    rw [he, he]; exact load_iff f s x ht i j
  cases h : target s x with
  | none =>
    apply (target_eq_none_iff _ _).mpr
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact lt_of_not_ge (fun h' => (not_le_of_gt ((target_eq_none_iff _ _).mp h i)) ((hfit i).mp h'))
  | some i =>
    change target (s.map f) (f x) = some (e i)
    obtain ⟨hi, hmax, hfirst⟩ := (target_eq_some_iff _ _ _).mp h
    apply (target_eq_some_iff _ _ _).mpr
    refine ⟨(hfit i).mpr hi, ?_, ?_⟩
    · intro k hk
      obtain ⟨j, rfl⟩ := e.surjective k
      exact (hle j i).mpr (hmax j ((hfit j).mp hk))
    · intro k hk heq
      obtain ⟨j, rfl⟩ := e.surjective k
      exact hfirst j ((hfit j).mp hk)
        (le_antisymm ((hle j i).mp heq.le) ((hle i j).mp heq.ge))

theorem step_map_of_signs (f : ℝ →+ ℝ) (hf : f 1 = 1) (s : State) (x : ℝ)
    (ht : PreservesSigns f (stepTests s x)) :
    step (s.map f) (f x) = (step s x).map f := by
  have hm := target_map_of_signs f hf s x ht
  cases h : target s x with
  | none => simp [step, h, hm]
  | some i => simp [step, h, hm, List.get_eq_getElem, List.map_set]

/-- The finite family of all comparison probes for the original ordered trace. -/
noncomputable def traceTests (I : Instance) (π : Order I) : List ℝ :=
  (List.finRange I.n).flatMap fun j => stepTests (stateAfter I π j.val) (I.size (π j))

private theorem local_signs (I : Instance) (π : Order I) (f : ℝ →+ ℝ)
    (h : PreservesSigns f (traceTests I π)) (j : Fin I.n) :
    PreservesSigns f (stepTests (stateAfter I π j.val) (I.size (π j))) :=
  fun z hz => h z (List.mem_flatMap.mpr ⟨j, by simp, hz⟩)

/-- The same labelled items, with their sizes changed by an additive map. -/
def mapSizes (I : Instance) (f : ℝ →+ ℝ)
    (hp : ∀ j, 0 < f (I.size j)) (hc : ∀ j, f (I.size j) ≤ 1) : Instance :=
  ⟨I.n, I.n_pos, fun j => f (I.size j), hp, hc⟩

/-- Each prefix has the same ordered bin indices and transformed loads. -/
theorem stateAfter_mapSizes (I : Instance) (π : Order I) (f : ℝ →+ ℝ) (hf : f 1 = 1)
    (hp : ∀ j, 0 < f (I.size j)) (hc : ∀ j, f (I.size j) ≤ 1)
    (h : PreservesSigns f (traceTests I π)) (t : ℕ) (ht : t ≤ I.n) :
    stateAfter (mapSizes I f hp hc) π t = (stateAfter I π t).map f := by
  induction t with
  | zero => simp [stateAfter, runFrom]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    rw [show t + 1 = j.val + 1 by rfl,
      stateAfter_succ (mapSizes I f hp hc) π j, stateAfter_succ I π j]
    rw [show stateAfter (mapSizes I f hp hc) π j.val = (stateAfter I π j.val).map f
      from ih (by omega)]
    exact step_map_of_signs f hf _ _ (local_signs I π f h j)

/-- Index-only formulation of `target`, also useful when equalities change the state type. -/
noncomputable def targetIndex (s : State) (x : ℝ) : ℕ :=
  ((target s x).map Fin.val).getD s.length

theorem targetIndex_map_of_signs (f : ℝ →+ ℝ) (hf : f 1 = 1) (s : State) (x : ℝ)
    (h : PreservesSigns f (stepTests s x)) : targetIndex (s.map f) (f x) = targetIndex s x := by
  rw [targetIndex, targetIndex, target_map_of_signs f hf s x h]
  cases target s x <;> simp

/-- Exact trace transfer, including ties, openings, and exact fits. -/
theorem destAt_mapSizes (I : Instance) (π : Order I) (f : ℝ →+ ℝ) (hf : f 1 = 1)
    (hp : ∀ j, 0 < f (I.size j)) (hc : ∀ j, f (I.size j) ≤ 1)
    (h : PreservesSigns f (traceTests I π)) (j : Fin I.n) :
    destAt (mapSizes I f hp hc) π j = destAt I π j := by
  change targetIndex (stateAfter (mapSizes I f hp hc) π j.val) (f (I.size (π j))) =
    targetIndex (stateAfter I π j.val) (I.size (π j))
  rw [stateAfter_mapSizes I π f hf hp hc h _ j.isLt.le]
  exact targetIndex_map_of_signs f hf _ _ (local_signs I π f h j)

theorem bins_mapSizes (I : Instance) (π : Order I) (f : ℝ →+ ℝ) (hf : f 1 = 1)
    (hp : ∀ j, 0 < f (I.size j)) (hc : ∀ j, f (I.size j) ≤ 1)
    (h : PreservesSigns f (traceTests I π)) : bins (mapSizes I f hp hc) π = bins I π := by
  change (stateAfter (mapSizes I f hp hc) π I.n).length = (stateAfter I π I.n).length
  rw [stateAfter_mapSizes I π f hf hp hc h _ le_rfl, List.length_map]

end BFAbsolute.DosaSgall
