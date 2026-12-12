import BFAsymptotic.WarmClockPredictable
import BFAsymptotic.WarmSSNumberedWords

namespace BFAsymptotic.WarmClock
open BFShared WarmLogged WarmTrials WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*} {m u s : ℕ}

abbrev Small (size : A → ℝ) := {a : A // size a ≤ 1/2}

/-- After a deterministic block's earlier history, mask and large labels
have been fixed, place a small word on its increasing small positions.
The fixed word outside those positions includes the earlier prefix;
entries after the block can be arbitrary. -/
def patch (size : A → ℝ) (pos : Fin s ↪ Fin m) (base : Fin m → A) (w : Fin s → Small size) (i : Fin m) : A :=
  if h : ∃ j, pos j = i then (w (Classical.choose h)).val else base i

@[simp] theorem patch_at (size : A → ℝ) (pos : Fin s ↪ Fin m) (base : Fin m → A) (w : Fin s → Small size)
    (j : Fin s) : patch size pos base w (pos j) = (w j).val := by
  unfold patch
  have h : ∃ l, pos l = pos j := ⟨j,rfl⟩
  rw [dif_pos h,pos.injective (Classical.choose_spec h)]

theorem patch_past (size : A → ℝ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A)
    (w v : Fin s → Small size) (j : Fin s) (h : ∀ i < j, w i = v i) :
    ∀ i < pos j, patch size pos base w i = patch size pos base v i := by
  intro i hi
  unfold patch
  split
  · rename_i he
    rw [h _ (hm.lt_iff_lt.mp ((Classical.choose_spec he).trans_lt hi))]
  · rfl

/-- `history` holds all revealed small letters, including ones that
were not selected. Reading its length chooses the next small visit;
using arbitrary defaults past this length cannot affect its flag. -/
def maskedSelector (P : CausalPolicy A m u) (initial : State) (size : A → ℝ)
    (start : ℕ) (pos : Fin s ↪ Fin m) (base : Fin m → A) (fallback : Small size) (history : List (Small size)) : Bool :=
  if h : history.length < s then
    let w := patch size pos base (fun j => history[j.val]?.getD fallback)
    wants (phaseBefore (P.run initial size w) start (P.calendar (.inl (pos ⟨history.length,h⟩))).val)
  else false

theorem masked_selector_is_real (P : CausalPolicy A m u) (initial : State) (size : A → ℝ)
    (start : ℕ) (pos : Fin s ↪ Fin m) (hm : StrictMono pos) (base : Fin m → A) (fallback : Small size)
    (w : Fin s → Small size) (j : Fin s) (history : List (Small size)) (hl : history.length = j.val)
    (hw : ∀ i : Fin s, i < j → history[i.val]? = some (w i)) :
    maskedSelector P initial size start pos base fallback history =
      wants (phaseBefore (P.run initial size (patch size pos base w)) start (P.calendar (.inl (pos j))).val) := by
  have h : history.length < s := hl ▸ j.isLt
  have hj : (⟨history.length,h⟩ : Fin s) = j := Fin.ext hl
  simp only [maskedSelector,dif_pos h,hj]
  apply P.record_flag_predictable
  apply patch_past size pos hm base _ _ j
  intro i hi
  simp only [hw i hi,Option.getD_some]

/-- Appending the actual selected coordinate and advancing history are
separate actions. This list does not discard a selected letter after a
cancelled or unfinished trial. -/
def recorded {H B : Type*} (want : H → Bool) (step : H → B → H) (init : H) : List B → List B
  | [] => []
  | a::l => if want init then a :: recorded want step (step init a) l else recorded want step (step init a) l

theorem recorded_length {H B : Type*} (want : H → Bool) (step : H → B → H) (init : H) (l : List B) :
    (recorded want step init l).length ≤ l.length := by
  induction l generalizing init with
  | nil => simp [recorded]
  | cons x xs ih => have hh := ih (step init x); simp only [recorded]; split <;> simp <;> omega

/-- The observer's padded word has the actual recorded list as prefix
(up to its fixed output capacity). This is a deterministic equality
and is not an assertion about which epoch happens to complete. -/
theorem observe_record_prefix {H B : Type*} (take : H → Bool) (step : H → B → H) (init : H)
    {n k : ℕ} (w : Fin n → B) (pad : Fin k → B) (i : Fin k)
    (hi : i.val < (recorded take step init (List.ofFn w)).length) :
    PredictableTrials.observe take step init n k w pad i =
      (recorded take step init (List.ofFn w))[i.val] := by
  induction n generalizing k init with
  | zero => simp [recorded] at hi
  | succ n ih =>
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      simp only [List.ofFn_succ,recorded] at hi ⊢
      rw [PredictableTrials.observe]
      by_cases ht : take init = true
      · simp only [if_pos ht] at hi ⊢
        refine Fin.cases (motive := fun j => ∀ hj : j.val < (w 0 :: recorded take step (step init (w 0)) (List.ofFn (Fin.tail w))).length,
          Fin.cons (α := fun _ => B) (w 0) (PredictableTrials.observe take step (step init (w 0)) n k (Fin.tail w) (Fin.tail pad)) j =
            (w 0 :: recorded take step (step init (w 0)) (List.ofFn (Fin.tail w)))[j.val]) ?_ (fun j => ?_) i hi
        · intro _
          simp
        · intro hj
          change (j.val+1) < (w 0 :: recorded take step (step init (w 0)) (List.ofFn (Fin.tail w))).length at hj
          simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj
          simpa only [Fin.cons_succ,List.getElem_cons_succ] using ih (step init (w 0)) (Fin.tail w) (Fin.tail pad) j hj
      · simp only [if_neg ht] at hi ⊢
        exact ih (step init (w 0)) (Fin.tail w) pad i hi

end
end BFAsymptotic.WarmClock
