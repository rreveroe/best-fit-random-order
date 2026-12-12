import BFAsymptotic.ThresholdHighBucket
import BFAsymptotic.WarmCausalPolicy

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Keep the original addresses in a shadow table even after a box
becomes too narrow. Its narrow loads may differ, and never enter a
normal wide-tail selection. This representation avoids reindexing ties. -/
def WideAgree (w : ℝ) (s z : State) : Prop :=
  s.Forall₂ (fun a b => a = b ∨ (1-a ≤ w ∧ 1-b ≤ w)) z

theorem wide_same (w : ℝ) (s : State) : WideAgree w s s := by
  induction s with
  | nil => exact .nil
  | cons a s ih => exact .cons (Or.inl rfl) ih

theorem wide_at {w : ℝ} {s z : State} (h : WideAgree w s z) (i : Fin s.length) :
    s.get i = z.get (Fin.cast h.length_eq i) ∨ (1-s.get i ≤ w ∧ 1-z.get (Fin.cast h.length_eq i) ≤ w) := by
  exact (List.forall₂_iff_get.mp h).2 i.val i.isLt (Fin.cast h.length_eq i).isLt

theorem wide_set {w : ℝ} {s z : State} (h : WideAgree w s z) (i : Fin s.length) (a b : ℝ)
    (hh : a=b ∨ (1-a ≤ w ∧ 1-b ≤ w)) : WideAgree w (s.set i.val a) (z.set i.val b) := by
  induction h with
  | nil => exact i.elim0
  | @cons x y _ _ hxy _ ih =>
    refine Fin.cases (motive := fun i => WideAgree w ((x::_).set i.val a) ((y::_).set i.val b)) ?_ ?_ i
    · exact .cons hh (by assumption)
    · intro j
      exact .cons hxy (ih j)

theorem wide_ignore_narrow {w : ℝ} {s z : State} (h : WideAgree w s z) (i : Fin s.length)
    (x : ℝ) (hx : 0 ≤ x) (hn : 1-s.get i ≤ w) : WideAgree w (s.set i.val (s.get i+x)) z := by
  have hq : 1-z.get (Fin.cast h.length_eq i) ≤ w := by
    rcases wide_at h i with he | he
    · rwa [← he]
    · exact he.2
  have he := wide_set h i (s.get i+x) (z.get (Fin.cast h.length_eq i))
    (Or.inr ⟨by linarith only [hn,hx],hq⟩)
  have hz : z.set i.val (z.get (Fin.cast h.length_eq i)) = z := List.set_getElem_self (Fin.cast h.length_eq i).isLt
  rwa [hz] at he

theorem wide_append_same {w : ℝ} {s z : State} (h : WideAgree w s z) (x : ℝ) : WideAgree w (s++[x]) (z++[x]) := by
  induction h with
  | nil => exact .cons (Or.inl rfl) .nil
  | cons h₁ _ ih => exact .cons h₁ ih

private theorem wide_target_same {w x : ℝ} {s z : State} (h : WideAgree w s z) (hx : w < x) :
    (target s x).map (Fin.cast h.length_eq) = target z x := by
  have hfit (i : Fin s.length) : s.get i+x ≤ 1 ↔ z.get (Fin.cast h.length_eq i)+x ≤ 1 := by
    rcases wide_at h i with he | he
    · rw [he]
    · constructor <;> intro hh <;> linarith only [he.1,he.2,hx,hh]
  have heq (i : Fin s.length) (hi : s.get i+x ≤ 1) : s.get i = z.get (Fin.cast h.length_eq i) := by
    rcases wide_at h i with he | he
    · exact he
    · linarith only [he.1,hx,hi]
  cases hs : target s x with
  | none =>
    symm
    apply (target_eq_none_iff z x).mpr
    intro j
    let i := Fin.cast h.length_eq.symm j
    have hnot := (target_eq_none_iff s x).mp hs i
    have hh : ¬ z.get (Fin.cast h.length_eq i)+x ≤ 1 := mt (hfit i).mpr (not_le_of_gt hnot)
    exact lt_of_not_ge (by simpa only [i,Fin.cast_cast,Fin.cast_eq_self] using hh)
  | some i =>
    symm
    apply (target_eq_some_iff z x (Fin.cast h.length_eq i)).mpr
    obtain ⟨hi,hm,ht⟩ := (target_eq_some_iff s x i).mp hs
    refine ⟨(hfit i).mp hi,?_,?_⟩
    · intro j hj
      let k := Fin.cast h.length_eq.symm j
      have hj' : z.get (Fin.cast h.length_eq k)+x ≤ 1 := by simpa only [k,Fin.cast_cast,Fin.cast_eq_self] using hj
      have hk := (hfit k).mpr hj'
      have hr := hm k hk
      rw [heq i hi,heq k hk] at hr
      simpa only [k,Fin.cast_cast,Fin.cast_eq_self] using hr
    · intro j hj hload
      let k := Fin.cast h.length_eq.symm j
      have hj' : z.get (Fin.cast h.length_eq k)+x ≤ 1 := by simpa only [k,Fin.cast_cast,Fin.cast_eq_self] using hj
      have hk := (hfit k).mpr hj'
      have hr := ht k hk (by rw [heq i hi,heq k hk]; simpa only [k,Fin.cast_cast,Fin.cast_eq_self] using hload)
      exact hr

/-- A core item strictly larger than w makes the same genuine BF move
on both ordered wide views, with equality of the next view and lengths. -/
theorem wide_agree_core_step (w x : ℝ) (s z : State) (h : WideAgree w s z) (hx : w < x) :
    WideAgree w (step s x) (step z x) := by
  have hc := wide_target_same h hx
  cases hs : target s x with
  | none =>
    have hz : target z x = none := by simpa only [hs,Option.map_none] using hc.symm
    simp only [step,hs,hz]
    exact wide_append_same h x
  | some i =>
    let j := Fin.cast h.length_eq i
    have hz : target z x = some j := by simpa only [hs,Option.map_some,j] using hc.symm
    have hi := ((target_eq_some_iff s x i).mp hs).1
    have hh : s.get i = z.get j := by
      rcases wide_at h i with he | he
      · exact he
      · linarith only [he.1,hi,hx]
    simp only [step,hs,hz]
    exact wide_set h i _ _ (Or.inl (congrArg (fun a : ℝ => a+x) hh))

/-- A small piece protected by a feasible witness in [u,w] has no shadow
move. There is never a forced append for such an item. -/
theorem wide_agree_skip (u w x : ℝ) (s z : State) (h : WideAgree w s z)
    (hx : 0 ≤ x) (hxu : x ≤ u) (i : Fin s.length) (hi : u ≤ 1-s.get i ∧ 1-s.get i ≤ w) :
    WideAgree w (step s x) z := by
  obtain ⟨j,hj,hn⟩ := shield_step s x w i (by linarith only [hxu,hi.1]) hi.2
  simp only [step,hj]
  exact wide_ignore_narrow h j x hx hn

/-- An intermediate filler can be replayed causally as a permitted
external move. Its recipe uses the real current target only. -/
theorem wide_middle_move (w x : ℝ) (s z : State) (h : WideAgree w s z)
    (hx : 0 < x) (hcap : x ≤ 1) : ∃ z', WarmMove z z' ∧ WideAgree w (step s x) z' := by
  cases ht : target s x with
  | none => exact ⟨z++[x],.extraOpen z x hx hcap,by
      rw [step,ht]; exact wide_append_same h x⟩
  | some i =>
    by_cases hn : 1-s.get i ≤ w
    · exact ⟨z,.skip _,by rw [step,ht]; exact wide_ignore_narrow h i x hx.le hn⟩
    · let j := Fin.cast h.length_eq i
      have hh : s.get i = z.get j := by
        rcases wide_at h i with he | he
        · exact he
        · exact False.elim (hn he.1)
      have hfit := ((target_eq_some_iff s x i).mp ht).1
      refine ⟨z.set j.val (z.get j+x),.extraFill z j x hx (hh ▸ hfit),?_⟩
      rw [step,ht]
      exact wide_set h i _ _ (Or.inl (congrArg (fun a : ℝ => a+x) hh))

end
end BFAsymptotic
