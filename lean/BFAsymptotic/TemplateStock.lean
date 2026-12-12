import BFAsymptotic.TemplateRounding
import BFAsymptotic.TemplateFilling

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Every label of the rounded population supplies exactly one slot.
Only occupied boxes are kept in the sampling alphabet. -/
structure RoundedStock (J : Instance) {g : ℕ} (R : RoundedInventory J g) where
  bins : ℕ
  slots : TemplateSlots (Label J) bins
  same : ∀ i, slots.size i = R.size (R.kind i)
  occupied : Function.Surjective slots.box
  affordable : bins ≤ restrictedCost J Finset.univ+2*(rankWidth J.n g-1)
  bins_le_labels : bins ≤ J.n
  original_le : restrictedCost J Finset.univ ≤ bins

theorem RoundedStock.bins_pos {J : Instance} {g : ℕ} {R : RoundedInventory J g} (S : RoundedStock J R) : 0 < S.bins :=
  Nat.zero_lt_of_lt (S.slots.box ⟨0,J.n_pos⟩).isLt

private def activeBoxes {A : Type*} [Fintype A] {b : ℕ} (T : TemplateSlots A b) : Finset (Fin b) :=
  Finset.univ.image T.box

private def trimBoxes {A : Type*} [Fintype A] {b : ℕ} (T : TemplateSlots A b) : TemplateSlots A (activeBoxes T).card := by
  let d := (activeBoxes T).equivFin
  let f (a : A) := d ⟨T.box a,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
  have he (j : Fin (activeBoxes T).card) :
      Finset.univ.filter (fun a => f a = j) = Finset.univ.filter (fun a => T.box a = (d.symm j).val) := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change d _ = j ↔ _
    rw [Equiv.apply_eq_iff_eq_symm_apply,Subtype.ext_iff]
  exact ⟨f,T.size,T.nonneg,fun j => by rw [he]; exact T.cap _,fun j => by rw [he]; exact T.weight _⟩

private theorem trim_surjective {A : Type*} [Fintype A] {b : ℕ} (T : TemplateSlots A b) :
    Function.Surjective (trimBoxes T).box := by
  intro j
  let e := (activeBoxes T).equivFin
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp (e.symm j).property
  refine ⟨a,?_⟩
  change e _ = j
  have h : (⟨T.box a,Finset.mem_image_of_mem T.box (Finset.mem_univ a)⟩ : ↥(activeBoxes T)) = e.symm j := Subtype.ext ha
  rw [h,Equiv.apply_symm_apply]

private theorem all_singleton_cost (J : Instance) : restrictedCost J Finset.univ ≤ J.n := by
  apply (restricted_cost_spec J Finset.univ).2
  refine ⟨some,by simp,fun j => ?_⟩
  have he : Finset.univ.filter (fun i : Label J => some i = some j) = {j} := by ext a; simp
  rw [he,Finset.sum_singleton,Finset.sum_singleton]
  refine ⟨J.size_le_one j,?_⟩
  unfold countWeight
  split <;> decide

/-- Construct the box stock from the actual restricted optimum via the
rank shift. Take a minimum rounded packing, then discard empty rows.
The original labels are never merged. -/
theorem rounded_stock (J : Instance) {g : ℕ} (R : RoundedInventory J g) : Nonempty (RoundedStock J R) := by
  let D := restrictedCost J Finset.univ
  let K := R.asInstance
  obtain ⟨f,hf,hrow⟩ := (restricted_cost_spec J Finset.univ).1
  let original := templateOfPacking J f (fun i => (hf i).mpr (Finset.mem_univ i)) hrow
  have hcost : restrictedCost K Finset.univ ≤ D+2*(rankWidth J.n g-1) := by
    have hv := restricted_from_slots K Finset.univ R.retained (Finset.subset_univ _) original R.shift
      R.shift_size (fun i => (R.shift_role i).le)
    exact ((restricted_cost_spec K Finset.univ).2 _ hv).trans (Nat.add_le_add_left R.omitted _)
  let b := restrictedCost K Finset.univ
  obtain ⟨v,hv,hcap⟩ := (restricted_cost_spec K Finset.univ).1
  let T := templateOfPacking K v (fun i => (hv i).mpr (Finset.mem_univ i)) hcap
  let U := trimBoxes T
  let e : ↥(Finset.univ : Finset (Label J)) ↪ Label J := Function.Embedding.subtype _
  have hn : (activeBoxes T).card ≤ b := by simpa only [Fintype.card_fin] using Finset.card_le_univ (activeBoxes T)
  have h0 : ((Finset.univ : Finset (Label J))\Finset.univ).card = 0 := by simp
  have hfit := restricted_from_slots J Finset.univ Finset.univ (Finset.Subset.refl _) U e
    (fun i => R.up i.val) (fun i => (R.role_exact i.val).ge)
  have hD := (restricted_cost_spec J Finset.univ).2 _ hfit
  rw [h0,Nat.add_zero] at hD
  exact ⟨⟨(activeBoxes T).card,U,fun _ => rfl,trim_surjective T,hn.trans hcost,hn.trans (all_singleton_cost K),hD⟩⟩

namespace RoundedStock
variable {J : Instance} {g : ℕ} {R : RoundedInventory J g} (T : RoundedStock J R)

def stockHist (j : Fin T.bins) (i : Bool × Fin g) : ℕ :=
  (Finset.univ.filter (fun a : Label J => T.slots.box a = j ∧ R.kind a = i)).card

theorem stockHist_total_class (i : Bool × Fin g) :
    (∑ j, T.stockHist j i) = (Finset.univ.filter (fun a => R.kind a = i)).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter (fun a => R.kind a = i)) Finset.univ T.slots.box
  simpa [stockHist,Finset.filter_filter,and_comm] using h

theorem stockHist_total_box (j : Fin T.bins) : ∑ i, T.stockHist j i ≤ 3 := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter (fun a => T.slots.box a = j)) Finset.univ R.kind
  have he : (∑ i, T.stockHist j i) = (Finset.univ.filter (fun a => T.slots.box a = j)).card := by
    simpa [stockHist,Finset.filter_filter] using h
  rw [he]
  have hw := T.slots.weight j
  apply le_trans _ hw
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum (fun i _ => by unfold countWeight; split <;> decide)

/-- A sampled copy is indexed by draw and original label, so multiple
copies of a single original box still have disjoint slots. -/
abbrev DrawSlot {b : ℕ} (w : Fin b → Fin T.bins) := Σ j : Fin b, {a : Label J // T.slots.box a = w j}

private theorem draw_row_sum {b : ℕ} (w : Fin b → Fin T.bins) (j : Fin b) {V : Type*} [AddCommMonoid V]
    (f : Label J → V) :
    (∑ x : DrawSlot T w with x.1 = j, f x.2.val) = ∑ a with T.slots.box a = w j, f a := by
  let e : {x : DrawSlot T w // x.1 = j} ≃ {a : Label J // T.slots.box a = w j} :=
    { toFun := fun x => ⟨x.val.2.val,x.val.2.property.trans (congrArg w x.property)⟩
      invFun := fun x => ⟨⟨j,x⟩,rfl⟩
      left_inv := by rintro ⟨⟨i,x⟩,h⟩; dsimp at h; subst i; rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ x : {x : DrawSlot T w // x.1 = j}, f x.val.2.val := Finset.sum_subtype _ (by simp) _
    _ = ∑ a : {a : Label J // T.slots.box a = w j}, f a.val := e.sum_comp (fun a => f a.val)
    _ = _ := (Finset.sum_subtype _ (by simp) f).symm

def drawnSlots {b : ℕ} (w : Fin b → Fin T.bins) : TemplateSlots (DrawSlot T w) b :=
  ⟨Sigma.fst,fun s => T.slots.size s.2.val,fun s => T.slots.nonneg s.2.val,
    fun j => by rw [draw_row_sum T w j T.slots.size]; exact T.slots.cap _,
    fun j => by rw [draw_row_sum T w j (fun a => countWeight (T.slots.size a))]; exact T.slots.weight _⟩

theorem draw_hist_total {b : ℕ} (w : Fin b → Fin T.bins) (i : Bool × Fin g) :
    ((Finset.univ : Finset (DrawSlot T w)).filter (fun s => R.kind s.2.val = i)).card =
      ∑ j : Fin b, T.stockHist (w j) i := by
  rw [← Fintype.card_subtype]
  let e : {s : DrawSlot T w // R.kind s.2.val = i} ≃
      (Σ j : Fin b, {a : Label J // T.slots.box a = w j ∧ R.kind a = i}) :=
    {toFun := fun s => ⟨s.val.1,⟨s.val.2.val,s.val.2.property,s.property⟩⟩,
     invFun := fun r => ⟨⟨r.1,⟨r.2.val,r.2.property.1⟩⟩,r.2.property.2⟩,
     left_inv := fun _ => rfl,right_inv := fun _ => rfl}
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [Fintype.card_subtype,stockHist]

end RoundedStock
end
end BFAsymptotic
