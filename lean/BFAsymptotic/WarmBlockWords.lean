import BFAsymptotic.WarmScoreLocality

namespace BFAsymptotic.WarmClock
open BFShared WarmSampling
open scoped Classical

noncomputable section
variable {A : Type*} {m u h : ℕ}

/-- A deterministic interval in the external and regular clock. `site`
lists exactly its h regular coordinates, in increasing order. -/
structure BlockWindow (P : CausalPolicy A m u) (h : ℕ) where
  start : ℕ
  stop : ℕ
  site : Fin h ↪ Fin m
  ordered : StrictMono site
  sites : ∀ i, (start ≤ (P.calendar (.inl i)).val ∧ (P.calendar (.inl i)).val < stop) ↔ ∃ j, site j = i

/-- Fill indicated coordinates; the word at the other coordinates is
unchanged. This operation does not require the replacement to be injective. -/
def fillWord {X : Type*} {n k : ℕ} (site : Fin k ↪ Fin n) (base : Fin n → X)
    (w : Fin k → X) (i : Fin n) : X :=
  if hi : ∃ j, site j = i then w (Classical.choose hi) else base i

@[simp] theorem fillWord_at {X : Type*} {n k : ℕ} (site : Fin k ↪ Fin n) (base : Fin n → X)
    (w : Fin k → X) (j : Fin k) : fillWord site base w (site j) = w j := by
  unfold fillWord
  have he : ∃ i, site i = site j := ⟨j,rfl⟩
  rw [dif_pos he,site.injective (Classical.choose_spec he)]

theorem fillWord_else {X : Type*} {n k : ℕ} (site : Fin k ↪ Fin n) (base : Fin n → X)
    (w : Fin k → X) (i : Fin n) (hi : ¬ ∃ j, site j = i) : fillWord site base w i = base i :=
  dif_neg hi

namespace BlockWindow
variable {P : CausalPolicy A m u} (D : BlockWindow P h)

def runWord {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (w : Fin h → B) : Input A :=
  P.run initial size (fillWord D.site base (label ∘ w))

def countWord {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (w : Fin h → B) : ℕ :=
  (blockCompletions (D.runWord initial size base label w) D.start D.stop).card

def scoreWord {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (reserved : Finset A) (w : Fin h → B) : ℕ :=
  virtualBlockScore (D.runWord initial size base label w) D.start D.stop reserved

theorem word_bounds {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (reserved : Finset A) (w : Fin h → B) :
    D.scoreWord initial size base label reserved w ≤ D.countWord initial size base label w ∧
      D.countWord initial size base label w ≤ h := by
  let I := D.runWord initial size base label w
  let C := blockCompletions I D.start D.stop
  refine ⟨virtual_score_le_births ..,?_⟩
  have hi (t : ↥C) : ∃ j : Fin h, P.calendar (.inl (D.site j)) = t.val := by
    obtain ⟨ht,⟨p⟩⟩ := (Finset.mem_filter.mp t.property).2
    obtain ⟨i,hi,_⟩ := P.regular_only initial size (fillWord D.site base (label ∘ w)) t.val p.secondLabel p.smallSecond.1
    have hs : D.start ≤ t.val.val := p.inBlock.trans p.ordered.le
    obtain ⟨j,hj⟩ := (D.sites i).mp (by rw [hi]; exact ⟨hs,ht⟩)
    exact ⟨j,by rw [hj,hi]⟩
  let f (t : ↥C) := Classical.choose (hi t)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hx := Classical.choose_spec (hi x)
    have hy := Classical.choose_spec (hi y)
    exact hx.symm.trans ((congrArg (fun j => P.calendar (.inl (D.site j))) he).trans hy)
  simpa only [countWord,I,C,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The running policy needs the revealed prefix, not just a list of
loads, since an external action may also read the earlier labels. Given
that history and the block word, the later suffix is irrelevant. -/
theorem word_agrees_with_replay {B : Type*} (initial : State) (size : A → ℝ)
    (base full : Fin m → A) (label : B → A) (reserved : Finset A) (w : Fin h → B)
    (hist : ∀ i, (P.calendar (.inl i)).val < D.start → base i = full i)
    (sameBlock : ∀ j, label (w j) = full (D.site j)) :
    D.countWord initial size base label w = (blockCompletions (P.run initial size full) D.start D.stop).card ∧
    D.scoreWord initial size base label reserved w = virtualBlockScore (P.run initial size full) D.start D.stop reserved := by
  have ha : ∀ i, (P.calendar (.inl i)).val < D.stop → fillWord D.site base (label ∘ w) i = full i := by
    intro i hi
    by_cases hd : D.start ≤ (P.calendar (.inl i)).val
    · obtain ⟨j,rfl⟩ := (D.sites i).mp ⟨hd,hi⟩
      rw [fillWord_at]
      exact sameBlock j
    · rw [fillWord_else _ _ _ _ (fun he => hd ((D.sites i).mpr he).1)]
      exact hist i (Nat.lt_of_not_ge hd)
  have hp : ClockPrefix (D.runWord initial size base label w) (P.run initial size full) D.stop :=
    ⟨rfl,rfl,rfl,(P.visible_history initial size _ _ D.stop ha).2⟩
  exact ⟨hp.completion_count_eq D.start D.stop le_rfl,hp.virtual_score_eq D.start D.stop le_rfl reserved⟩

/-- The same scoring run is legal for every with-replacement word, with
no injectivity assumption. -/
theorem runWord_legal {B : Type*} (initial : State) (size : A → ℝ) (base : Fin m → A)
    (label : B → A) (w : Fin h → B) (hI : ∀ x ∈ initial, 0 ≤ x ∧ x ≤ 1)
    (hA : ∀ a, 0 < size a ∧ size a ≤ 1) : (D.runWord initial size base label w).Legal :=
  P.run_legal initial size _ hI hA

end BlockWindow
end
end BFAsymptotic.WarmClock
