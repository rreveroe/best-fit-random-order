import BFAbsolute.Head.PivotCount
import BFAbsolute.Head.PivotGaps
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

namespace BFAbsolute.Head.Pivot

open scoped BigOperators

/-- Rotation from canonical coordinates (marked slot `a`) into the circle
whose marked slot is `c`. The orientation of the slots is unchanged. -/
def cutRotate {n : ℕ} [NeZero n] (a c : Fin n) : Equiv.Perm (Fin n) where
  toFun j := j + (c - a)
  invFun j := j - (c - a)
  left_inv j := add_sub_cancel_right j (c - a)
  right_inv j := sub_add_cancel j (c - a)

@[simp] theorem cutRotate_at_mark {n : ℕ} [NeZero n] (a c : Fin n) : cutRotate a c a = c := by
  change a + (c - a) = c
  abel

/-- If the canonical virtual slot is last, canonical slot zero is read first,
immediately after the marked slot of the original circle. -/
theorem cutRotate_from_last {m : ℕ} (c j : Fin (m + 1)) :
    cutRotate (Fin.last m) c j = c + (j + 1) := by
  have h : (Fin.last m : Fin (m + 1)) + 1 = 0 := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_last, Fin.val_one', Fin.val_zero, Nat.add_mod_mod, Nat.mod_self]
  change j + (c - Fin.last m) = c + (j + 1)
  rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_right h]
  abel

/-- Linear-coordinate permutations with virtual label `v` at canonical slot `a`. -/
abbrev CutAssignment {n : ℕ} (a v : Fin n) := {σ : Equiv.Perm (Fin n) // σ a = v}

private def normalizeAssignment {n : ℕ} [NeZero n] (a v : Fin n) (σ : Equiv.Perm (Fin n)) :
    CutAssignment a v :=
  ⟨(cutRotate a (virtualSlot v σ)).trans σ, by simp [virtualSlot]⟩

private def denormalizeAssignment {n : ℕ} [NeZero n] (a v c : Fin n) (p : CutAssignment a v) :
    Equiv.Perm (Fin n) := (cutRotate a c).symm.trans p.val

private theorem virtualSlot_denormalize {n : ℕ} [NeZero n] (a v c : Fin n) (p : CutAssignment a v) :
    virtualSlot v (denormalizeAssignment a v c p) = c := by
  symm
  apply ((denormalizeAssignment a v c p).eq_symm_apply).2
  change p.val ((cutRotate a c).symm c) = v
  rw [show (cutRotate a c).symm c = a from (cutRotate a c).eq_symm_apply.mpr (cutRotate_at_mark a c) |>.symm]
  exact p.property

/-- Every normalized assignment has one original assignment for each choice
of virtual slot. The two maps rotate all slots, not just the virtual label. -/
def markedAssignmentEquiv {n : ℕ} [NeZero n] (a v : Fin n) :
    Equiv.Perm (Fin n) ≃ CutAssignment a v × Fin n where
  toFun σ := (normalizeAssignment a v σ, virtualSlot v σ)
  invFun p := denormalizeAssignment a v p.2 p.1
  left_inv σ := by
    apply Equiv.ext
    intro j
    simp [denormalizeAssignment, normalizeAssignment]
  right_inv p := by
    have hc := virtualSlot_denormalize a v p.2 p.1
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro j
      simp only [normalizeAssignment, Equiv.trans_apply]
      rw [hc]
      simp [denormalizeAssignment]
    · exact hc

/-- The joint rotation bijection. `rotate c` reindexes the gaps from the mark
`c` into the canonical coordinates and must be a bijection of the gap space. -/
def markedCircleEquiv {n : ℕ} [NeZero n] {G : Type*} (a v : Fin n)
    (rotate : Fin n → G ≃ G) :
    (G × Equiv.Perm (Fin n)) ≃ (G × CutAssignment a v) × Fin n where
  toFun x := ((rotate (virtualSlot v x.2) x.1, normalizeAssignment a v x.2), virtualSlot v x.2)
  invFun y := ((rotate y.2).symm y.1.1, denormalizeAssignment a v y.2 y.1.2)
  left_inv x := by
    apply Prod.ext
    · exact (rotate (virtualSlot v x.2)).symm_apply_apply x.1
    · exact (markedAssignmentEquiv a v).left_inv x.2
  right_inv y := by
    have h := (markedAssignmentEquiv a v).right_inv (y.1.2, y.2)
    have hc : virtualSlot v (denormalizeAssignment a v y.2 y.1.2) = y.2 := congrArg Prod.snd h
    apply Prod.ext
    · apply Prod.ext
      · change rotate (virtualSlot v (denormalizeAssignment a v y.2 y.1.2))
          ((rotate y.2).symm y.1.1) = y.1.1
        rw [hc, Equiv.apply_symm_apply]
      · exact congrArg Prod.fst h
    · exact hc

/-- Erase the old virtual slot from the output of the joint rotation. -/
def cutData {n : ℕ} [NeZero n] {G : Type*} (a v : Fin n)
    (rotate : Fin n → G ≃ G) (x : G × Equiv.Perm (Fin n)) : G × CutAssignment a v :=
  (markedCircleEquiv a v rotate x).1

/-- Exact fiber of the cut map: one preimage per old virtual slot, even if
some or all of the gap lists are empty and rotations of them coincide. -/
def cutDataFiberEquiv {n : ℕ} [NeZero n] {G : Type*} (a v : Fin n)
    (rotate : Fin n → G ≃ G) (y : G × CutAssignment a v) :
    {x : G × Equiv.Perm (Fin n) // cutData a v rotate x = y} ≃ Fin n where
  toFun x := virtualSlot v x.val.2
  invFun c := ⟨(markedCircleEquiv a v rotate).symm (y, c), by
    unfold cutData
    rw [Equiv.apply_symm_apply]⟩
  left_inv x := by
    apply Subtype.ext
    change (markedCircleEquiv a v rotate).symm (y, (markedCircleEquiv a v rotate x.val).2) = x.val
    have he : (y, (markedCircleEquiv a v rotate x.val).2) = markedCircleEquiv a v rotate x.val :=
      Prod.ext x.property.symm rfl
    rw [he, Equiv.symm_apply_apply]
  right_inv c := by
    change (markedCircleEquiv a v rotate ((markedCircleEquiv a v rotate).symm (y, c))).2 = c
    rw [Equiv.apply_symm_apply]

private theorem uniformMean_of_equiv_prod_fin {n : ℕ} [NeZero n] {X Y : Type*}
    [Fintype X] [Fintype Y] (e : X ≃ Y × Fin n) (f : Y → ℝ) :
    (∑ x, f (e x).1) / Fintype.card X = (∑ y, f y) / Fintype.card Y := by
  have hs : (∑ x, f (e x).1) = ∑ y : Y × Fin n, f y.1 := Equiv.sum_comp e (fun q => f q.1)
  rw [hs, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_mul]
  rw [mul_comm (n : ℝ), mul_div_mul_right _ _ (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)]

/-- The corresponding exact uniform measure identity, valid for every real
valued statistic of the normalized data, not just goodness indicators. -/
theorem cutData_uniform_mean {n : ℕ} [NeZero n] {G : Type*} [Fintype G] (a v : Fin n)
    (rotate : Fin n → G ≃ G) (f : G × CutAssignment a v → ℝ) :
    (∑ x : G × Equiv.Perm (Fin n), f (cutData a v rotate x)) /
        Fintype.card (G × Equiv.Perm (Fin n)) =
      (∑ y : G × CutAssignment a v, f y) / Fintype.card (G × CutAssignment a v) :=
  uniformMean_of_equiv_prod_fin (markedCircleEquiv a v rotate) f

/-- Ordered gaps with fixed label inventory, indexed by their circle slots. -/
abbrev IndexedGaps {α : Type*} (n : ℕ) (labels : List α) :=
  {g : Fin n → List α // (List.ofFn g).flatten.Perm labels}

/-- Rotating the slots permutes gaps without altering any gap's internal order. -/
def reindexGaps {α : Type*} {n : ℕ} (labels : List α) (r : Equiv.Perm (Fin n)) :
    IndexedGaps n labels ≃ IndexedGaps n labels where
  toFun g := ⟨g.val ∘ r, (r.ofFn_comp_perm g.val).flatten.trans g.property⟩
  invFun g := ⟨g.val ∘ r.symm, (Equiv.Perm.ofFn_comp_perm r.symm g.val).flatten.trans g.property⟩
  left_inv g := Subtype.ext (funext fun i => by simp)
  right_inv g := Subtype.ext (funext fun i => by simp)

private theorem ofFn_getElem_len {α : Type*} (l : List α) {n : ℕ} (h : l.length = n) :
    (List.ofFn fun i : Fin n => l[i.val]'(h.symm ▸ i.isLt)) = l := by
  subst n
  exact List.ofFn_getElem l

/-- Indexed gaps are exactly the ordered gap lists used by the linear split
bijection. The canonical cut keeps all gaps, including the final one. -/
def indexedGapsLinearEquiv {α : Type*} (neg : α → Bool) (labels : List α) :
    IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a)) ≃
      GapWord.LabelledGaps neg labels where
  toFun g := ⟨List.ofFn g.val, List.length_ofFn, g.property⟩
  invFun gs := ⟨fun i => gs.val[i.val]'(gs.property.1.symm ▸ i.isLt), by
    rw [ofFn_getElem_len gs.val gs.property.1]
    exact gs.property.2⟩
  left_inv g := by
    apply Subtype.ext
    funext i
    exact List.getElem_ofFn _
  right_inv gs := by
    apply Subtype.ext
    exact ofFn_getElem_len gs.val gs.property.1

/-- Delete the marked slot and the virtual label. The remaining permutation
is in the increasing order of the remaining indices on each side. -/
def cutAssignmentLinearEquiv {m : ℕ} (a v : Fin (m + 1)) :
    CutAssignment a v ≃ Equiv.Perm (Fin m) :=
  let e := Equiv.equivCongr (finSuccEquiv' a) (Equiv.refl (Fin (m + 1)))
  (e.subtypeEquiv (by intro σ; simp [e])).trans
    ((Equiv.optionSubtype v).trans (Equiv.equivCongr (Equiv.refl _) (finSuccAboveEquiv v).symm))

theorem cutAssignmentLinearEquiv_label {m : ℕ} (a v : Fin (m + 1))
    (p : CutAssignment a v) (i : Fin m) :
    v.succAbove (cutAssignmentLinearEquiv a v p i) = p.val (a.succAbove i) := by
  change ((finSuccAboveEquiv v) ((finSuccAboveEquiv v).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- A labelled permutation can be read as an ordered list, bijectively when
the inventory has no repeated labels. -/
noncomputable def permLinearOrderEquiv {α : Type*} (labels : List α) (h : labels.Nodup) :
    Equiv.Perm (Fin labels.length) ≃ {w : List α // w.Perm labels} := by
  classical
  let e := List.Nodup.getEquiv labels h
  let f (σ : Equiv.Perm (Fin labels.length)) : {w : List α // w.Perm labels} :=
    ⟨List.ofFn (fun i => labels.get (σ i)),
      (Equiv.Perm.ofFn_comp_perm σ labels.get).trans (by rw [List.ofFn_get])⟩
  apply Equiv.ofBijective f
  constructor
  · intro σ τ hστ
    apply Equiv.ext
    intro i
    apply e.injective
    apply Subtype.ext
    exact congrFun (List.ofFn_injective (congrArg Subtype.val hστ)) i
  · intro w
    let d := List.Nodup.getEquiv w.val (w.property.symm.nodup h)
    let σ := (finCongr w.property.length_eq.symm).trans
      (d.trans ((Equiv.subtypeEquivRight (fun x => w.property.mem_iff (a := x))).trans e.symm))
    refine ⟨σ, Subtype.ext ?_⟩
    change List.ofFn (fun i => labels.get (σ i)) = w.val
    refine Eq.trans ?_ (ofFn_getElem_len w.val w.property.length_eq)
    apply congrArg List.ofFn
    funext i
    change (e (e.symm _)).val = _
    rw [Equiv.apply_symm_apply]
    rfl

theorem permLinearOrderEquiv_apply {α : Type*} (labels : List α) (h : labels.Nodup)
    (σ : Equiv.Perm (Fin labels.length)) :
    (permLinearOrderEquiv labels h σ).val = List.ofFn (fun i => labels.get (σ i)) := rfl

/-- An indexed gap circle and a labelled assignment are equivalent to a linear
word and its old virtual slot. Thus retaining the mark counts each linear
word with exactly the same multiplicity, even for rotation-invariant gaps. -/
noncomputable def labelledCircleWordEquiv {α : Type*} (neg : α → Bool) (labels : List α)
    (h : (labels.filter neg).Nodup) :
    (IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a)) ×
      Equiv.Perm (Fin ((labels.filter neg).length + 1))) ≃
      {w : List α // w.Perm labels} × Fin ((labels.filter neg).length + 1) :=
  let last := Fin.last (labels.filter neg).length
  let rot c := reindexGaps (labels.filter (fun a => !neg a)) (cutRotate last c)
  let linear := ((indexedGapsLinearEquiv neg labels).prodCongr
    ((cutAssignmentLinearEquiv last last).trans (permLinearOrderEquiv (labels.filter neg) h))).trans
    (GapWord.labelledGapProductEquiv neg labels).symm
  (markedCircleEquiv last last rot).trans (linear.prodCongr (Equiv.refl _))

/-- The same encoding directly into permutations of the original distinct
label inventory rather than the equivalent subtype of linear words. -/
noncomputable def labelledCircleShuffleEquiv {α : Type*} (neg : α → Bool) (labels : List α)
    (h : labels.Nodup) :
    (IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a)) ×
      Equiv.Perm (Fin ((labels.filter neg).length + 1))) ≃
      Equiv.Perm (Fin labels.length) × Fin ((labels.filter neg).length + 1) :=
  (labelledCircleWordEquiv neg labels (h.filter _)).trans
    ((permLinearOrderEquiv labels h).symm.prodCongr (Equiv.refl _))

/-- Pushing the uniform indexed-gap and assignment pair through the cut gives
the uniform original labelled shuffle. This identity holds for any statistic
of the resulting permutation, including indicators. -/
theorem labelledCircleShuffle_uniform_mean {α : Type*} (neg : α → Bool) (labels : List α)
    (h : labels.Nodup)
    [Fintype (IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a)))]
    (f : Equiv.Perm (Fin labels.length) → ℝ) :
    (∑ x, f (labelledCircleShuffleEquiv neg labels h x).1) /
        Fintype.card (IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a)) ×
          Equiv.Perm (Fin ((labels.filter neg).length + 1))) =
      (∑ σ, f σ) / Fintype.card (Equiv.Perm (Fin labels.length)) :=
  uniformMean_of_equiv_prod_fin (labelledCircleShuffleEquiv neg labels h) f

end BFAbsolute.Head.Pivot
