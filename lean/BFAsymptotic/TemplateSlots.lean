import BFAsymptotic.RestrictedBudget
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- A restricted packing certificate as a set of labelled slots.
The physical size and the restricted weight both have to fit. -/
structure TemplateSlots (S : Type*) [Fintype S] (b : ℕ) where
  box : S → Fin b
  size : S → ℝ
  nonneg : ∀ s, 0 ≤ size s
  cap : ∀ j, ∑ s with box s = j, size s ≤ 1
  weight : ∀ j, ∑ s with box s = j, countWeight (size s) ≤ 3

private theorem sum_slots_mono {A B R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (s : Finset A) (t : Finset B) (e : A ↪ B) (f : A → R) (g : B → R)
    (hm : ∀ i ∈ s, e i ∈ t) (hf : ∀ i ∈ s, f i ≤ g (e i)) (hg : ∀ j ∈ t, 0 ≤ g j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  calc
    _ ≤ ∑ i ∈ s, g (e i) := Finset.sum_le_sum hf
    _ = ∑ j ∈ s.map e, g j := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact hm i hi) (fun j hj _ => hg j hj)

/-- Inject selected labels into feasible slots; give a separate singleton
bin to each other selected label. Only the declared selected labels are
assigned. Neither this construction nor its proof uses online BF. -/
theorem restricted_from_slots (J : Instance) (W G : Finset (Label J)) (hG : G ⊆ W)
    {S : Type*} [Fintype S] {b : ℕ} (T : TemplateSlots S b) (slot : ↥G ↪ S)
    (hs : ∀ i : ↥G, J.size i.val ≤ T.size (slot i))
    (hw : ∀ i : ↥G, countWeight (J.size i.val) ≤ countWeight (T.size (slot i))) :
    RestrictedFeasible J W (b+(W\G).card) := by
  let C := W\G
  let ec := C.equivFin
  let assign (i : Label J) : Option (Fin (b+C.card)) :=
    if hi : i ∈ G then some (finSumFinEquiv (.inl (T.box (slot ⟨i,hi⟩))))
    else if hc : i ∈ C then some (finSumFinEquiv (.inr (ec ⟨i,hc⟩))) else none
  refine ⟨assign,?_,?_⟩
  · intro i
    by_cases hi : i ∈ G
    · simp [assign,hi,hG hi]
    · simp [assign,hi,C]
  · intro j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    cases j with
    | inl j =>
      let D := Finset.univ.filter (fun i : ↥G => T.box (slot i) = j)
      have he : Finset.univ.filter (fun i => assign i = some (finSumFinEquiv (Sum.inl j))) = D.map (Function.Embedding.subtype _) := by
        ext i
        by_cases hi : i ∈ G
        · simp [assign,hi,D,Finset.mem_map]
        · by_cases hc : i ∈ C
          · have hn : assign i ≠ some (finSumFinEquiv (Sum.inl j)) := by
              dsimp only [assign]
              rw [dif_neg hi,dif_pos hc]
              intro h
              exact Sum.noConfusion (finSumFinEquiv.injective (Option.some.inj h))
            simp only [Finset.mem_filter,Finset.mem_univ,true_and,hn,Finset.mem_map,false_iff]
            rintro ⟨a,_,rfl⟩
            exact hi a.property
          · simp [assign,hi,hc,D,Finset.mem_map]
      rw [he,Finset.sum_map,Finset.sum_map]
      have hm (i : ↥G) (hi : i ∈ D) : slot i ∈ Finset.univ.filter (fun s => T.box s = j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      exact ⟨(sum_slots_mono D _ slot (fun i => J.size i.val) _ hm (fun i _ => hs i)
        (fun i _ => T.nonneg i)).trans (T.cap j),
        (sum_slots_mono D _ slot (fun i => countWeight (J.size i.val)) _ hm (fun i _ => hw i)
          (fun _ _ => Nat.zero_le _)).trans (T.weight j)⟩
    | inr j =>
      let i := (ec.symm j).val
      have hi : i ∈ C := (ec.symm j).property
      have he : Finset.univ.filter (fun a => assign a = some (finSumFinEquiv (Sum.inr j))) = {i} := by
        ext a
        by_cases ha : a ∈ G
        · have hn : a ≠ i := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ ha)
          have hn' : assign a ≠ some (finSumFinEquiv (Sum.inr j)) := by
            dsimp only [assign]
            rw [dif_pos ha]
            intro h
            exact Sum.noConfusion (finSumFinEquiv.injective (Option.some.inj h))
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,hn,hn']
        · by_cases hc : a ∈ C
          · have hh : ec ⟨a,hc⟩ = j ↔ a = i := by
              rw [← ec.apply_symm_apply j,Equiv.apply_eq_iff_eq,Subtype.ext_iff]
            simp [assign,ha,hc,hh]
          · have hn : a ≠ i := fun h => hc (h ▸ hi)
            simp [assign,ha,hc,hn]
      rw [he,Finset.sum_singleton,Finset.sum_singleton]
      refine ⟨J.size_le_one i,?_⟩
      unfold countWeight
      split <;> decide

/-- Convert a witness packing into genuine slots carrying the original
label, size, and assigned bin. Empty boxes contribute no slots. -/
def templateOfPacking (J : Instance) {b : ℕ} (f : Label J → Option (Fin b))
    (ht : ∀ i, (f i).isSome = true) (hv : ∀ j, (∑ i with f i = some j, J.size i) ≤ 1 ∧
      (∑ i with f i = some j, countWeight (J.size i)) ≤ 3) : TemplateSlots (Label J) b := by
  let p (i : Label J) := (f i).get (ht i)
  have he (i : Label J) : f i = some (p i) := (Option.some_get (ht i)).symm
  exact ⟨p,J.size,fun i => (J.size_pos i).le,fun j => by simpa only [he,Option.some.injEq] using (hv j).1,
    fun j => by simpa only [he,Option.some.injEq] using (hv j).2⟩

end
end BFAsymptotic
