import BFAsymptotic.WarmSSCalendar

namespace BFAsymptotic.WarmSampling
open scoped Classical

noncomputable section

private theorem mean_prod_type {B C : Type*} [Fintype B] [Fintype C] (f : B × C → ℝ) :
    mean f = mean (fun b => mean (fun c => f (b,c))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  calc
    _ = ((∑ b, ∑ c, f (b,c)) / (Fintype.card C:ℝ)) / (Fintype.card B:ℝ) := by rw [div_div,mul_comm (Fintype.card C:ℝ)]
    _ = _ := by simp only [div_eq_mul_inv,Finset.sum_mul]

/-- Fixed different coordinates in a uniform product are independent.
The other coordinates can vary freely in a fiber, even when there are
only two coordinates in total. -/
theorem mean_two_fixed {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] [Nonempty B]
    (i j : J) (hij : i ≠ j) (f : B × B → ℝ) :
    mean (fun w : J → B => f (w i,w j)) = mean (fun x => mean (fun y => f (x,y))) := by
  let p (w : J → B) : B × B := (w i,w j)
  let J' := {l : J // l ≠ i ∧ l ≠ j}
  have hcard (b : B × B) : Fintype.card {w // p w = b} = (Fintype.card B)^(Fintype.card J') := by
    let d : {w // p w = b} ≃ (J' → B) := {
      toFun := fun w k => w.val k.val
      invFun := fun u => ⟨fun k => if hi : k = i then b.1 else if hj : k = j then b.2 else u ⟨k,hi,hj⟩,
        by simp [p,Ne.symm hij]⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext k
        have hi : w.val i = b.1 := congrArg Prod.fst w.property
        have hj : w.val j = b.2 := congrArg Prod.snd w.property
        by_cases he : k = i
        · subst k; simp [hi]
        · by_cases he' : k = j
          · subst k; simp [he,hj]
          · simp [he,he']
      right_inv := by intro u; funext k; simp [k.property] }
    simpa only [Fintype.card_fun] using Fintype.card_congr d
  have hp : 0 < Fintype.card B := Fintype.card_pos
  exact (uniform_mean_of_constant_fibers p _ (pow_pos hp _) hcard f).trans (mean_prod_type f)

/-- A single demand group has its 2g real positions even if its labels
will be reserved. Turning it into an array of g pairs is only a bijective
reindexing for the product law. -/
def flattenGroup (A : Type*) (g : ℕ) : (Fin g → A × A) ≃ (Fin (2*g) → A) where
  toFun w i := (finSumFinEquiv.symm ((finCongr (two_mul g)) i)).elim (fun j => (w j).1) (fun j => (w j).2)
  invFun v j := (v ((finCongr (two_mul g)).symm (finSumFinEquiv (.inl j))),
    v ((finCongr (two_mul g)).symm (finSumFinEquiv (.inr j))))
  left_inv w := by
    funext j
    exact Prod.ext (by simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Sum.elim_inl])
      (by simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Sum.elim_inr])
  right_inv v := by
    funext j
    obtain ⟨p,hp⟩ := finSumFinEquiv.surjective ((finCongr (two_mul g)) j)
    have he : j = (finCongr (two_mul g)).symm (finSumFinEquiv p) := by rw [hp]; simp
    subst j
    cases p <;> simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]

def numberedMatch {A : Type*} [Fintype A] {g N : ℕ} (size : A → ℝ) (reserved : A → Prop)
    (w : Fin (N+1) → Fin g → A × A) (j : Fin N) : ℝ :=
  (ssMatch size reserved (w j.castSucc) (flattenGroup A g (w j.succ)):ℝ)

/-- Every planned interface, not only those later realized, obeys the
same independent two-group estimate on the padded uniform word. -/
theorem numbered_deficit_mean {A : Type*} [Fintype A] [Nonempty A] (size : A → ℝ)
    (reserved : A → Prop) (hs : ∀ a, 0 < size a ∧ size a ≤ 1/2) (g N : ℕ) (j : Fin N) :
    mean (fun w : Fin (N+1) → Fin g → A × A =>
      max 0 ((g:ℝ)*ssKappa size reserved-numberedMatch size reserved w j)) ≤ 25*Real.sqrt (g:ℝ) := by
  let f (v : (Fin g → A × A) × (Fin g → A × A)) :=
    max 0 ((g:ℝ)*ssKappa size reserved-(ssMatch size reserved v.1 (flattenGroup A g v.2):ℝ))
  have h : j.castSucc ≠ j.succ := by
    intro he
    have hv : j.val = j.val+1 := congrArg Fin.val he
    omega
  change mean (fun w : Fin (N+1) → Fin g → A × A => f (w j.castSucc,w j.succ)) ≤ _
  apply (mean_two_fixed (J := Fin (N+1)) (B := Fin g → A × A) j.castSucc j.succ h f).le.trans
  have hf (w : Fin g → A × A) : mean (fun v => f (w,v)) = mean (fun v : Fin (2*g) → A =>
      max 0 ((g:ℝ)*ssKappa size reserved-(ssMatch size reserved w v:ℝ))) :=
    mean_comp (flattenGroup A g) (fun v : Fin (2*g) → A =>
      max 0 ((g:ℝ)*ssKappa size reserved-(ssMatch size reserved w v:ℝ)))
  simp only [hf]
  exact ss_deficit_mean size reserved hs g

/-- No stage of this sum is conditioned on the number of completed
epochs. The record law can be instantiated by the predictable padding
construction, while completion is an arbitrary statistic of the history. -/
theorem ss_calendar_from_record_law {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A]
    (p : CycleLaw Ω) (size : A → ℝ) (reserved : A → Prop) (hs : ∀ a, 0 < size a ∧ size a ≤ 1/2)
    {g N : ℕ} (hg : 0 < g) (C : Ω → ℕ) (hc : ∀ x, C x/g-1 ≤ N)
    (records : Ω → Fin (N+1) → Fin g → A × A)
    (hrecord : ∀ f : (Fin (N+1) → Fin g → A × A) → ℝ, p.average (fun x => f (records x)) = mean f) :
    ssKappa size reserved*p.average (fun x => (C x:ℝ)) ≤
      p.average (fun x => realizedInterfaces g (C x) (numberedMatch size reserved (records x))) +
      2*(g:ℝ)+25*N*Real.sqrt (g:ℝ) := by
  have hk : 0 ≤ ssKappa size reserved ∧ ssKappa size reserved ≤ 1 := by
    unfold ssKappa
    refine ⟨le_min (by norm_num) (le_ciInf (fun z => ?_)),min_le_left _ _⟩
    unfold ssProfile
    exact add_nonneg (fraction_bounds _).1 (mul_nonneg (by norm_num) (fraction_bounds _).1)
  apply pad_calendar_mean p g hg C hc _ hk
  intro j
  rw [hrecord (fun w => max 0 ((g:ℝ)*ssKappa size reserved-numberedMatch size reserved w j))]
  exact numbered_deficit_mean size reserved hs g N j

end
end BFAsymptotic.WarmSampling
