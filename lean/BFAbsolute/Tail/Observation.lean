import BFAbsolute.Cut.Trace
import BFAbsolute.Tail.SuffixMean

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section

variable {I : Instance}

private theorem coreClock_exists (π : Order I) :
    ∃ f : Fin (coreLabels I).card ↪o Fin I.n, ∀ j,
      π (f j) = (projectOrder I (coreLabels I) π ((coreLabels I).equivFin.symm j)).val := by
  let w := projectWordOf I (coreLabels I) (projectOrder I (coreLabels I) π)
  have hw : w.Sublist (word I π) := by
    rw [show w = project I (coreLabels I) π from projectWordOf_projectOrder I _ π]
    exact List.filter_sublist
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hw
  have h₁ : (coreLabels I).card = w.length := by simp [w, projectWordOf]
  have h₂ : (word I π).length = I.n := by simp [word]
  let a := Fin.castLEOrderEmb h₁.le
  let b := Fin.castLEOrderEmb h₂.le
  refine ⟨a.trans (f.trans b), fun j => ?_⟩
  simpa [a, b, w, projectWordOf, word, List.get_eq_getElem, Fin.castLEOrderEmb] using (hf (a j)).symm

namespace NearCell

variable (e : NearCell I) (π : Order I)

/-- Actual arrival indices of the projected cores, in increasing time order. -/
def coreArrival (_e : NearCell I) (π : Order I) : Fin (coreLabels I).card ↪o Fin I.n :=
  Classical.choose (coreClock_exists π)

include e in
theorem coreArrival_label (j : Fin (coreLabels I).card) :
    π (e.coreArrival π j) = (projectOrder I (coreLabels I) π ((coreLabels I).equivFin.symm j)).val :=
  Classical.choose_spec (coreClock_exists π) j

theorem coreArrival_mem (j : Fin (coreLabels I).card) : π (e.coreArrival π j) ∈ coreLabels I := by
  rw [e.coreArrival_label π j]
  exact Subtype.property _

theorem mem_range_coreArrival (i : Fin I.n) : (∃ j, e.coreArrival π j = i) ↔ π i ∈ coreLabels I := by
  constructor
  · rintro ⟨j, rfl⟩
    exact e.coreArrival_mem π j
  · intro hi
    let ρ := projectOrder I (coreLabels I) π
    refine ⟨(coreLabels I).equivFin (ρ.symm ⟨π i, hi⟩), π.injective ?_⟩
    rw [e.coreArrival_label]
    change (ρ ((coreLabels I).equivFin.symm ((coreLabels I).equivFin (ρ.symm ⟨π i, hi⟩)))).val = _
    simp

theorem coreArrival_size (j : Fin (coreLabels I).card) :
    I.size (π (e.coreArrival π j)) = coreSizeAt (projectOrder I (coreLabels I) π) j.val := by
  rw [e.coreArrival_label, coreSizeAt, dif_pos j.isLt]

theorem dust_between_coreArrival {j k : Fin (coreLabels I).card}
    (hjk : k.val = j.val + 1) {i : Fin I.n}
    (h₁ : e.coreArrival π j < i) (h₂ : i < e.coreArrival π k) : I.size (π i) ≤ 1 / 4 := by
  apply le_of_not_gt
  intro hi
  have hm : π i ∈ coreLabels I := by simpa [coreLabels, rowCore] using hi
  obtain ⟨l, rfl⟩ := (e.mem_range_coreArrival π i).mpr hm
  have h₃ : j.val < l.val := (e.coreArrival π).lt_iff_lt.mp h₁
  have h₄ : l.val < k.val := (e.coreArrival π).lt_iff_lt.mp h₂
  omega

/-- The prefix immediately before the first suffix core, or the full run for an empty suffix. -/
def observation : ℕ :=
  if h : (coreLabels I).card - e.suffixLength < (coreLabels I).card then
    (e.coreArrival π ⟨_, h⟩).val
  else I.n

theorem observation_le : e.observation π ≤ I.n := by
  unfold observation
  split
  · exact Fin.isLt _ |>.le
  · exact le_rfl

theorem observation_le_coreArrival_iff (j : Fin (coreLabels I).card) :
    e.observation π ≤ (e.coreArrival π j).val ↔ (coreLabels I).card - e.suffixLength ≤ j.val := by
  unfold observation
  split
  · exact (e.coreArrival π).le_iff_le
  · have h := (e.coreArrival π j).isLt
    have hj := j.isLt
    omega

/-- Nonnegative signed weight of the actual label at an arrival; dust has weight zero. -/
def arrivalWeight (i : Fin I.n) : ℝ :=
  if h : π i ∈ coreLabels I then e.coreWeight ⟨π i, h⟩ else 0

theorem arrivalWeight_nonneg (i : Fin I.n) : 0 ≤ e.arrivalWeight π i := by
  unfold arrivalWeight
  split
  · exact (e.coreWeight_pos _).le
  · exact le_rfl

theorem mem_suffixSlots_iff (a : Core (I := I)) :
    a ∈ e.suffixSlots ↔ (coreLabels I).card - e.suffixLength ≤ ((coreLabels I).equivFin a).val := by
  classical
  let lo := (coreLabels I).card - e.suffixLength
  have hlo : lo + e.suffixLength = (coreLabels I).card := Nat.sub_add_cancel e.suffixLength_le
  simp only [suffixSlots, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    change (coreLabels I).equivFin.symm ⟨lo + j.val, _⟩ = a at hj
    rw [← hj, Equiv.apply_symm_apply]
    exact Nat.le_add_right _ _
  · intro ha
    let n := ((coreLabels I).equivFin a).val
    have hn : n < (coreLabels I).card := ((coreLabels I).equivFin a).isLt
    change lo ≤ n at ha
    let j : Fin e.suffixLength := ⟨n - lo, by omega⟩
    refine ⟨j, ?_⟩
    change (coreLabels I).equivFin.symm ⟨lo + j.val, _⟩ = a
    apply (coreLabels I).equivFin.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (by dsimp [j]; omega)

def suffixArrivals : Finset (Fin I.n) :=
  Finset.univ.filter fun i => e.observation π ≤ i.val ∧ π i ∈ coreLabels I

@[simp] theorem mem_suffixArrivals (i : Fin I.n) :
    i ∈ e.suffixArrivals π ↔ e.observation π ≤ i.val ∧ π i ∈ coreLabels I := by
  simp [suffixArrivals]

theorem suffixWeight_eq_sum_arrivalWeight :
    e.suffixWeight π = ∑ i ∈ e.suffixArrivals π, e.arrivalWeight π i := by
  classical
  unfold suffixWeight readSum
  let f (a : Core (I := I)) := e.coreArrival π ((coreLabels I).equivFin a)
  refine Finset.sum_bij (fun a _ => f a) ?_ ?_ ?_ ?_
  · intro a ha
    exact (e.mem_suffixArrivals π _).mpr
      ⟨(e.observation_le_coreArrival_iff π _).mpr ((e.mem_suffixSlots_iff a).mp ha),
        e.coreArrival_mem π _⟩
  · intro a _ b _ hab
    exact (coreLabels I).equivFin.injective ((e.coreArrival π).injective hab)
  · intro i hi
    obtain ⟨ht, hc⟩ := (e.mem_suffixArrivals π i).mp hi
    obtain ⟨j, rfl⟩ := (e.mem_range_coreArrival π i).mpr hc
    refine ⟨(coreLabels I).equivFin.symm j, (e.mem_suffixSlots_iff _).mpr ?_, ?_⟩
    · simpa only [Equiv.apply_symm_apply] using (e.observation_le_coreArrival_iff π j).mp ht
    · simp [f]
  · intro a _
    have ha := e.coreArrival_mem π ((coreLabels I).equivFin a)
    simp only [f, arrivalWeight, dif_pos ha]
    congr 1
    apply Subtype.ext
    change ((projectOrder I (coreLabels I) π) a).val = π (e.coreArrival π ((coreLabels I).equivFin a))
    simpa only [Equiv.symm_apply_apply] using (e.coreArrival_label π ((coreLabels I).equivFin a)).symm

/-- A bin already above half at observation that stays at most three quarters. -/
def HasGuard : Prop :=
  cutTime I π (1 / 4) ≤ e.observation π ∧
    ∃ b < (stateAfter I π (e.observation π)).length,
      1 / 2 < load (stateAfter I π (e.observation π)) b ∧
        load (stateAfter I π I.n) b ≤ 3 / 4

end NearCell
end
end BFAbsolute.Tail
