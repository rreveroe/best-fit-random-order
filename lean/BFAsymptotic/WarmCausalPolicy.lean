import BFAsymptotic.WarmJointTrials

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTrials
open scoped Classical

noncomputable section

/-- An external slot cannot disguise a regular arrival. A proposal that
would be illegal on a comparison history is treated as a skip. Thus a
policy legal on the real histories is not changed on those histories. -/
inductive Extra where
  | openBox (x : ℝ)
  | fillBox (j : ℕ) (x : ℝ)
  | skip

def Extra.action {A : Type*} : Extra → Action A
  | .openBox x => .extraOpen x
  | .fillBox j x => .extraFill j x
  | .skip => .skip

def Extra.safe {A : Type*} (size : A → ℝ) (s : Table) (e : Extra) : Action A :=
  if (Extra.action e).Legal size s then e.action else .skip

theorem Extra.safe_legal {A : Type*} (size : A → ℝ) (s : Table) (e : Extra) :
    (e.safe size s).Legal size s := by
  unfold Extra.safe
  split <;> simp_all [Action.Legal]

theorem Extra.safe_not_regular {A : Type*} (size : A → ℝ) (s : Table) (e : Extra) (a : A) :
    e.safe size s ≠ .regular a := by
  unfold Extra.safe
  split <;> cases e <;> simp [Extra.action]

/-- An externally fixed slot calendar, and at each slot a rule whose
input includes only regular labels strictly before that slot. Any
independent external seed may be fixed when choosing this function. -/
structure CausalPolicy (A : Type*) (m u : ℕ) where
  calendar : Fin m ⊕ Fin u ≃ Fin (m+u)
  chronological : StrictMono (fun j => calendar (Sum.inl j))
  chooseExtra (t : Fin (m+u)) : ({j : Fin m // calendar (Sum.inl j) < t} → A) → Table → Extra

namespace CausalPolicy
variable {A : Type*} {m u : ℕ}

def chosen (P : CausalPolicy A m u) (s : Table) (size : A → ℝ) (w : Fin m → A) (t : ℕ) : Action A :=
  if h : t < m+u then
    match P.calendar.symm ⟨t,h⟩ with
    | .inl j => .regular (w j)
    | .inr _ => (P.chooseExtra ⟨t,h⟩ (fun j => w j.val) s).safe size s
  else .skip

def log (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A) : ℕ → Table
  | 0 => beginWith initial
  | t+1 =>
    let s := log P initial size w t
    replay size s (P.chosen s size w t)

def run (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A) : Input A :=
  ⟨m+u,initial,size,fun t => P.chosen (P.log initial size w t) size w t⟩

@[simp] theorem frame_run (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A) (t : ℕ) :
    (P.run initial size w).frame t = P.log initial size w t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Input.frame,ih]; rfl

theorem run_legal (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A)
    (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1) (hA : ∀ a, 0 < size a ∧ size a ≤ 1) :
    (P.run initial size w).Legal := by
  refine ⟨hI,fun t ht => ?_⟩
  change t < m+u at ht
  rw [frame_run]
  change (P.chosen _ size w t).Legal size _
  rw [chosen,dif_pos ht]
  split
  · exact hA _
  · exact Extra.safe_legal ..

theorem run_on_regular (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A) (j : Fin m) :
    (P.run initial size w).action (P.calendar (.inl j)).val = .regular (w j) := by
  have ht := (P.calendar (.inl j)).isLt
  simp only [run,chosen,dif_pos ht]
  change (match P.calendar.symm (P.calendar (.inl j)) with
    | .inl i => Action.regular (w i)
    | .inr _ => _) = _
  rw [Equiv.symm_apply_apply]

theorem regular_only (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A)
    (t : Fin (m+u)) (a : A) (h : (P.run initial size w).action t.val = .regular a) :
    ∃ j : Fin m, P.calendar (.inl j) = t ∧ w j = a := by
  have ht := t.isLt
  simp only [run,chosen,dif_pos ht] at h
  cases he : P.calendar.symm t with
  | inl j =>
    have he' := P.calendar.apply_symm_apply t
    rw [he] at he'
    exact ⟨j,he',Action.regular.inj (by simpa only [he] using h)⟩
  | inr j =>
    simp only [he] at h
    exact False.elim (Extra.safe_not_regular _ _ _ _ h)

theorem run_distinct (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w : Fin m → A)
    (hw : Function.Injective w) : (P.run initial size w).Distinct := by
  intro i j a hi hj
  obtain ⟨p, hp, hpa⟩ := P.regular_only initial size w i a hi
  obtain ⟨q, hq, hqa⟩ := P.regular_only initial size w j a hj
  have he : p = q := hw (hpa.trans hqa.symm)
  subst q
  exact hp.symm.trans hq

/-- The same strategy is replayed on an independent word and the real
permutation. At a fixed tick both past actions and the pre-arrival
frame depend only on the visible history at that tick. -/
theorem visible_history (P : CausalPolicy A m u) (initial : State) (size : A → ℝ) (w v : Fin m → A)
    (k : ℕ) (h : ∀ j, (P.calendar (.inl j)).val < k → w j = v j) :
    (P.run initial size w).frame k = (P.run initial size v).frame k ∧
      ∀ t < k, (P.run initial size w).action t = (P.run initial size v).action t := by
  induction k with
  | zero => exact ⟨rfl,fun t ht => (Nat.not_lt_zero t ht).elim⟩
  | succ k ih =>
    obtain ⟨hframe,hpast⟩ := ih (fun j hj => h j (Nat.lt.step hj))
    have haction : (P.run initial size w).action k = (P.run initial size v).action k := by
      simp only [frame_run] at hframe
      change P.chosen _ size w k = P.chosen _ size v k
      rw [hframe]
      unfold chosen
      split
      · rename_i ht
        split
        · rename_i j hj
          have he : P.calendar (.inl j) = ⟨k,ht⟩ := by rw [← hj,Equiv.apply_symm_apply]
          have hval : (P.calendar (.inl j)).val = k := congrArg Fin.val he
          rw [h j (by omega)]
        · have he : (fun j : {p : Fin m // P.calendar (.inl p) < ⟨k,ht⟩} => w j.val) = (fun j => v j.val) :=
            funext fun j => h j.val (Nat.lt.step j.property)
          rw [he]
      · rfl
    exact ⟨by rw [Input.frame,Input.frame,hframe,haction]; rfl,fun t ht => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · exact hpast t hlt
      · exact haction⟩

end CausalPolicy
end
end BFAsymptotic.WarmClock
