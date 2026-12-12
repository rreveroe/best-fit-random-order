import BFAbsolute.Cut.Return

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

/-- To certify a new size vector, evaluate it on the original physical receipt
sets; no test is selected from the changed trace. Exact old fits may become
strict fits, and ties may be refined as long as the earliest maximizer wins. -/
structure TraceRefinement (I : Instance) (π : Order I) (x : Label I → ℝ) : Prop where
  fit : ∀ (j : Fin I.n) (b : Fin (stateAfter I π j.val).length),
    (∑ i ∈ receipts I π b.val j.val, x (π i)) + x (π j) ≤ 1 ↔
      (stateAfter I π j.val).get b + I.size (π j) ≤ 1
  strict : ∀ (j : Fin I.n) (b c : Fin (stateAfter I π j.val).length),
    (stateAfter I π j.val).get b < (stateAfter I π j.val).get c →
      (∑ i ∈ receipts I π b.val j.val, x (π i)) < ∑ i ∈ receipts I π c.val j.val, x (π i)
  ties : ∀ (j : Fin I.n) (b c : Fin (stateAfter I π j.val).length),
    b.val < c.val → (stateAfter I π j.val).get b = (stateAfter I π j.val).get c →
      (∑ i ∈ receipts I π c.val j.val, x (π i)) < ∑ i ∈ receipts I π b.val j.val, x (π i)

private def withSizes (I : Instance) (x : Label I → ℝ)
    (hx : ∀ i, 0 < x i) (hcap : ∀ i, x i ≤ 1) : Instance := ⟨I.n, I.n_pos, x, hx, hcap⟩

private theorem target_of_refinement (I : Instance) (π : Order I) (x : Label I → ℝ)
    (hx : ∀ i, 0 < x i) (hcap : ∀ i, x i ≤ 1) (h : TraceRefinement I π x)
    (j : Fin I.n)
    (hlen : (stateAfter (withSizes I x hx hcap) π j.val).length = (stateAfter I π j.val).length)
    (hprev : ∀ i : Fin I.n, i.val < j.val → destAt (withSizes I x hx hcap) π i = destAt I π i) :
    target (stateAfter (withSizes I x hx hcap) π j.val) (x (π j)) =
      (target (stateAfter I π j.val) (I.size (π j))).map (Fin.cast hlen.symm) := by
  classical
  let J := withSizes I x hx hcap
  let s := stateAfter I π j.val
  let t := stateAfter J π j.val
  let e : Fin s.length ≃ Fin t.length := finCongr hlen.symm
  have hload (b : Fin s.length) : t.get (e b) = ∑ i ∈ receipts I π b.val j.val, x (π i) := by
    have hr : receipts J π b.val j.val = receipts I π b.val j.val := by
      ext i
      rw [mem_receipts, mem_receipts]
      exact ⟨fun ⟨hi, hd⟩ => ⟨hi, hd.trans (hprev i hi)⟩,
        fun ⟨hi, hd⟩ => ⟨hi, hd.trans (hprev i hi).symm⟩⟩
    rw [← load_eq_get _ (e b)]
    change load (stateAfter J π j.val) b.val = _
    rw [load_eq_sum_receipts J π b.val j.val j.isLt.le, hr]
    rfl
  have hf (b : Fin s.length) : t.get (e b) + x (π j) ≤ 1 ↔ s.get b + I.size (π j) ≤ 1 := by
    rw [hload]
    exact h.fit j b
  cases ht : target s (I.size (π j)) with
  | none =>
    change target t (x (π j)) = none
    apply (target_eq_none_iff _ _).2
    intro c
    obtain ⟨b, rfl⟩ := e.surjective c
    exact lt_of_not_ge (fun h => (not_le_of_gt ((target_eq_none_iff _ _).1 ht b)) ((hf b).1 h))
  | some b =>
    change target t (x (π j)) = some (e b)
    obtain ⟨hb, hmax, hfirst⟩ := (target_eq_some_iff _ _ _).1 ht
    have hbetter (c : Fin s.length) (hcb : c ≠ b) (hc : t.get (e c) + x (π j) ≤ 1) :
        t.get (e c) < t.get (e b) := by
      have hc' := (hf c).1 hc
      rcases lt_or_eq_of_le (hmax c hc') with hlt | heq
      · rw [hload, hload]
        exact h.strict j c b hlt
      · have he : b.val ≤ c.val := hfirst c hc' heq
        have hbl : b.val < c.val := lt_of_le_of_ne he (fun h => hcb (Fin.ext h.symm))
        rw [hload, hload]
        exact h.ties j b c hbl heq.symm
    apply (target_eq_some_iff _ _ _).2
    refine ⟨(hf b).2 hb, ?_, ?_⟩
    · intro c hc
      obtain ⟨a, rfl⟩ := e.surjective c
      by_cases h : a = b
      · rw [h]
      · exact (hbetter a h hc).le
    · intro c hc hEq
      obtain ⟨a, rfl⟩ := e.surjective c
      by_cases h : a = b
      · rw [h]
      · exact ((ne_of_lt (hbetter a h hc)) hEq).elim

private theorem step_length_none (s : State) (x : ℝ) (h : target s x = none) :
    (step s x).length = s.length + 1 := by simp [step, h]

private theorem step_length_some (s : State) (x : ℝ) (b : Fin s.length) (h : target s x = some b) :
    (step s x).length = s.length := by simp [step, h]

/-- Deterministic trace certificate for perturbation: all first-maximal
choices and the bin count are preserved. The three finite comparisons in
`TraceRefinement` are the only sign obligations on the new sizes. -/
theorem replay_refined_sizes (I : Instance) (π : Order I) (x : Label I → ℝ)
    (hx : ∀ i, 0 < x i) (hcap : ∀ i, x i ≤ 1) (h : TraceRefinement I π x) :
    let J := withSizes I x hx hcap
    bins J π = bins I π ∧ ∀ j : Fin I.n, destAt J π j = destAt I π j := by
  let J := withSizes I x hx hcap
  have hrun (t : ℕ) (ht : t ≤ I.n) :
      (stateAfter J π t).length = (stateAfter I π t).length ∧
      ∀ j : Fin I.n, j.val < t → destAt J π j = destAt I π j := by
    induction t with
    | zero =>
      constructor
      · simp [stateAfter, runFrom]
      · intro j hj; omega
    | succ t ih =>
      let j : Fin I.n := ⟨t, by omega⟩
      obtain ⟨hlen, hprev⟩ := ih (by omega)
      have htarget := target_of_refinement I π x hx hcap h j hlen hprev
      have hdest : destAt J π j = destAt I π j := by
        change ((target (stateAfter J π j.val) (x (π j))).map Fin.val).getD _ = _
        rw [htarget]
        cases he : target (stateAfter I π j.val) (I.size (π j)) with
        | none => simpa [destAt, he] using hlen
        | some b => simp [destAt, he]
      constructor
      · change (stateAfter J π (j.val + 1)).length = (stateAfter I π (j.val + 1)).length
        rw [stateAfter_succ, stateAfter_succ]
        cases he : target (stateAfter I π j.val) (I.size (π j)) with
        | none =>
          have hf : target (stateAfter J π j.val) (J.size (π j)) = none := by exact htarget.trans (congrArg _ he)
          exact (step_length_none _ _ hf).trans
            ((congrArg (fun m : ℕ => m + 1) hlen).trans (step_length_none _ _ he).symm)
        | some b =>
          have hf : target (stateAfter J π j.val) (J.size (π j)) = some (Fin.cast hlen.symm b) := by
            exact htarget.trans (congrArg _ he)
          exact (step_length_some _ _ _ hf).trans (hlen.trans (step_length_some _ _ _ he).symm)
      · intro i hi
        by_cases hil : i.val < t
        · exact hprev i hil
        · have hi' : i = j := Fin.ext (by dsimp [j]; omega)
          exact hi'.symm ▸ hdest
  obtain ⟨hb, hj⟩ := hrun I.n le_rfl
  exact ⟨hb, fun j => hj j j.isLt⟩

end BFAbsolute.DosaSgall
