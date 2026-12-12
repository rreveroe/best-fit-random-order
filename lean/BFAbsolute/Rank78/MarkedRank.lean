import BFAbsolute.Rank78.Inventory
import BFAbsolute.Rank78.FeeCounts
import Mathlib.Data.Fin.Tuple.Sort

namespace BFAbsolute.Rank78

open BFShared

noncomputable section

/-- Rank is zero-based. The fixed label enumeration gives a deterministic
way to break ties in the tuple sort. Strictly smaller labels never tie. -/
def markedRank (I : Instance) : Fin (markedLabels I).card ≃ (markedLabels I : Type) :=
  let e := (markedLabels I).equivFin.symm
  (Tuple.sort (fun j => I.size (e j).val)).trans e

theorem markedRank_monotone (I : Instance) : Monotone (fun j => I.size (markedRank I j).val) := by
  unfold markedRank
  exact Tuple.monotone_sort (fun j : Fin (markedLabels I).card => I.size (((markedLabels I).equivFin.symm j).val))

theorem rank_label_marked (I : Instance) (j : Fin (markedLabels I).card) :
    IsMarked (I.size (markedRank I j).val) := by
  classical
  have hm := (markedRank I j).property
  unfold markedLabels at hm
  exact (Finset.mem_filter.mp hm).2

private theorem earlier_of_smaller (I : Instance) (a b : Fin (markedLabels I).card)
    (h : I.size (markedRank I a).val < I.size (markedRank I b).val) : a < b := by
  by_contra! hba
  exact (not_lt_of_ge (markedRank_monotone I hba)) h

theorem weak_count_le_rank (I : Instance) (j : Fin (markedLabels I).card) :
    (feeWeak I (I.size (markedRank I j).val) Finset.univ).card ≤ j.val := by
  classical
  let S := feeWeak I (I.size (markedRank I j).val) Finset.univ
  let asMark (a : S) : (markedLabels I : Type) := ⟨a.val, by
    have ha := (Finset.mem_filter.mp a.property).2.1
    unfold markedLabels
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  let ind (a : S) := (markedRank I).symm (asMark a)
  have hlt (a : S) : ind a < j := by
    apply earlier_of_smaller I (ind a) j
    change I.size ((markedRank I) ((markedRank I).symm (asMark a))).val < _
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp a.property).2.2
  let E (a : S) : Fin j.val := ⟨(ind a).val, hlt a⟩
  have hinj : Function.Injective E := by
    intro a b h
    have hh := congrArg (fun z : Fin j.val => z.val) h
    have hi : ind a = ind b := Fin.ext hh
    have he := (markedRank I).symm.injective hi
    exact Subtype.ext (congrArg (fun z : (markedLabels I : Type) => z.val) he)
  have hc := Fintype.card_le_of_injective E hinj
  simpa only [Fintype.card_coe, Fintype.card_fin, S] using hc

/-- Earlier ranks have size at most the pivot size; equality causes no
problem for either of the small/middle mode sign bounds. -/
theorem earlier_size_le {I : Instance} {i j : Fin (markedLabels I).card} (h : i < j) :
    I.size (markedRank I i).val ≤ I.size (markedRank I j).val := markedRank_monotone I h.le

end

end BFAbsolute.Rank78
