import BFAsymptotic.WarmPolicyPairs

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTag WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*} {m u : ℕ}

private theorem ordinary_safe (s : Table) (size : A → ℝ) (e : Extra) : (e.safe size s).ordinary = 0 := by
  unfold Extra.safe
  split <;> cases e <;> rfl

private theorem ordinary_le {A : Type*} (e : Action A) : e.ordinary ≤ 1 := by cases e <;> simp [Action.ordinary]

private theorem clock_count_sum (I : Input A) (n : ℕ) :
    I.regularCount n = ∑ t ∈ Finset.range n, (I.action t).ordinary := by
  induction n with
  | zero => simp [Input.regularCount]
  | succ n ih => rw [Input.regularCount,Finset.sum_range_succ,ih]

private theorem clocks_total (I : Input A) (n : ℕ) : I.extraCount n+I.regularCount n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ordinary_le (I.action n)
    simp only [Input.extraCount,Input.regularCount]
    omega

namespace CausalPolicy

theorem run_clock_counts (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A) :
    let I := P.run initial size w
    I.regularCount I.n = m ∧ I.extraCount I.n = u := by
  dsimp only
  let I := P.run initial size w
  have hn : I.regularCount I.n = m := by
    rw [clock_count_sum]
    change (∑ t ∈ Finset.range (m+u), (I.action t).ordinary) = m
    rw [← Fin.sum_univ_eq_sum_range (fun t => (I.action t).ordinary),← Equiv.sum_comp P.calendar
      (fun t : Fin (m+u) => (I.action t.val).ordinary),Fintype.sum_sum_type]
    have hL (i : Fin m) : (I.action (P.calendar (.inl i)).val).ordinary = 1 := by rw [P.run_on_regular]; rfl
    have hR (j : Fin u) : (I.action (P.calendar (.inr j)).val).ordinary = 0 := by
      change (P.chosen _ size w _).ordinary = 0
      rw [chosen,dif_pos (P.calendar (.inr j)).isLt]
      change (match P.calendar.symm (P.calendar (.inr j)) with
        | .inl k => Action.regular (w k)
        | .inr _ => _).ordinary = 0
      rw [Equiv.symm_apply_apply]
      exact ordinary_safe ..
    simp [hL,hR]
  have hsum := clocks_total I I.n
  exact ⟨hn,by change I.extraCount I.n = u; change I.extraCount I.n+I.regularCount I.n = m+u at hsum; omega⟩

private def largeTick (size : A → ℝ) : Action A → ℕ
  | .regular a => if 1/2 < size a then 1 else 0
  | _ => 0

private theorem largeTick_safe (s : Table) (size : A → ℝ) (e : Extra) : largeTick size (e.safe size s) = 0 := by
  unfold Extra.safe
  split <;> cases e <;> rfl

private theorem largeTally_book (s : Table) : (warmTotals (book s)).large = tally (countTag L) s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    change (warmBinTotals b.log).large+(warmTotals (book s)).large = countTag L b+tally (countTag L) s
    rw [ih]
    congr 1
    rcases b with ⟨x,⟨old,xs⟩⟩
    cases old
    · cases xs with
      | nil => rfl
      | cons a as =>
        cases as with
        | nil => cases a <;> rfl
        | cons b bs => cases a <;> cases b <;> rfl
    · rfl

private theorem tallyL_tick (I : Input A) (t : ℕ) :
    tally (countTag L) (I.frame (t+1)) = tally (countTag L) (I.frame t)+largeTick I.size (I.action t) := by
  let s := I.frame t
  have hf (j : Fin s.length) (r : WarmTag) (x : ℝ) :
      tally (countTag L) (fill s j r x) = tally (countTag L) s + if r=L then 1 else 0 := by
    apply tally_fill
    cases r <;> simp [countTag,put,List.count_append]
  change tally (countTag L) (replay I.size s (I.action t)) = tally (countTag L) s+_
  cases he : I.action t with
  | regular a =>
    rw [replay,largeTick]
    cases ht : target (loads s) (I.size a) with
    | none =>
      rw [tally_open]
      unfold role
      split <;> simp [countTag]
    | some j =>
      rw [hf]
      unfold role
      split <;> simp
  | extraOpen x => simp [replay,tally_open,largeTick,countTag]
  | extraFill j x =>
    simp only [replay,largeTick,Nat.add_zero]
    split
    · simp [hf]
    · rfl
  | skip => simp [replay,largeTick]

private theorem tallyL_sum (I : Input A) (t : ℕ) :
    tally (countTag L) (I.frame t) = ∑ j ∈ Finset.range t, largeTick I.size (I.action j) := by
  induction t with
  | zero =>
    have H (s : State) : tally (countTag L) (beginWith s) = 0 := by
      induction s with
      | nil => rfl
      | cons x s ih => change 0+tally (countTag L) (beginWith s) = 0; rw [ih]
    simp [Input.frame,H]
  | succ t ih => rw [tallyL_tick,Finset.sum_range_succ,ih]

theorem run_large_count [Fintype A] (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m ≃ A) :
    (warmTotals (book ((P.run initial size w).frame (m+u)))).large = Fintype.card {a : A // 1/2 < size a} := by
  let I := P.run initial size w
  rw [largeTally_book,tallyL_sum,← Fin.sum_univ_eq_sum_range (fun t => largeTick I.size (I.action t)),
    ← Equiv.sum_comp P.calendar (fun t : Fin (m+u) => largeTick I.size (I.action t.val)),Fintype.sum_sum_type]
  have hL (j : Fin m) : largeTick I.size (I.action (P.calendar (.inl j)).val) = if 1/2 < size (w j) then 1 else 0 := by
    rw [P.run_on_regular]; rfl
  have hR (j : Fin u) : largeTick I.size (I.action (P.calendar (.inr j)).val) = 0 := by
    change largeTick size (P.chosen _ size w _) = 0
    rw [chosen,dif_pos (P.calendar (.inr j)).isLt]
    change largeTick size (match P.calendar.symm (P.calendar (.inr j)) with
      | .inl k => Action.regular (w k)
      | .inr _ => _) = 0
    rw [Equiv.symm_apply_apply]
    exact largeTick_safe ..
  simp only [hL,hR,Finset.sum_const_zero,Nat.add_zero]
  rw [Equiv.sum_comp w (fun a => if 1/2 < size a then (1:ℕ) else 0),Finset.sum_boole,Fintype.card_subtype]
  rfl

end CausalPolicy

/-- The terminal singleton ledger entry counts an actual pending box. -/
theorem clock_singleton_le_one (I : Input A) (h : I.Legal) : (warmTotals (book (I.frame I.n))).singleton ≤ 1 := by
  let table := I.frame I.n
  let f (b : Box) : ℕ := if SingleSeed b then 1 else 0
  have hf (b : Box) : (warmBinTotals b.log).singleton = f b := by
    rcases b with ⟨x,⟨old,xs⟩⟩
    cases old
    · cases xs with
      | nil => simp [f,SingleSeed,warmBinTotals]
      | cons a as =>
        cases as with
        | nil => cases a <;> simp [f,SingleSeed,warmBinTotals]
        | cons b bs => cases a <;> cases b <;> simp [f,SingleSeed,warmBinTotals]
    · simp [f,SingleSeed,warmBinTotals]
  have ht (s : Table) : (warmTotals (book s)).singleton = tally f s := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      change (warmBinTotals b.log).singleton+(warmTotals (book s)).singleton = f b+tally f s
      rw [hf,ih]
  rw [ht]
  have he : tally f table = ∑ i : Fin table.length, f (table.get i) := by
    unfold tally
    conv_lhs => rw [← List.ofFn_getElem table,List.map_ofFn]
    simp only [List.sum_ofFn,Function.comp_apply]
    rfl
  change tally f table ≤ 1
  rw [he]
  let T := (Finset.univ : Finset (Fin table.length)).filter (fun i => SingleSeed (table.get i))
  change (∑ i : Fin table.length, if SingleSeed (table.get i) then (1:ℕ) else 0) ≤ 1
  rw [Finset.sum_boole]
  change T.card ≤ 1
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,_,hs⟩ := I.prefix_segment h I.n le_rfl
  exact single_seed_unique I.initial h.1 hs i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end BFAsymptotic.WarmClock
