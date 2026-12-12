import BFAsymptotic.ThresholdActualHead

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

/-- Fix the filler positions and labels of the physical word. The
reference order is used only to enumerate the remaining core stock.
No outcome of Best Fit forms part of this choice. -/
def coreSites (I : Instance) (t : ℝ) (ρ : Order I) : Finset (Label I) :=
  Finset.univ.filter (fun i => t < I.size (ρ i))

abbrev CoreFiber (I : Instance) (t : ℝ) (ρ : Order I) := FrozenOutside (coreSites I t ρ) ρ

namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

abbrev N := (coreSites I t ρ).card

def site : Fin (N I t ρ) ↪o Label I := (coreSites I t ρ).orderEmbOfFin rfl

def stock : Fin (N I t ρ) ↪ Label I := chronologicalStock (coreSites I t ρ) rfl ρ

def coreOrder : CoreFiber I t ρ ≃ Equiv.Perm (Fin (N I t ρ)) := chronologicalFrozen (coreSites I t ρ) rfl ρ

theorem report (π : CoreFiber I t ρ) (i : Fin (N I t ρ)) :
    π.val (site I t ρ i) = stock I t ρ (coreOrder I t ρ π i) := (chronological_label_eq _ rfl _ π i).symm

theorem site_mem (i : Fin (N I t ρ)) : site I t ρ i ∈ coreSites I t ρ :=
  (coreSites I t ρ).orderEmbOfFin_mem rfl i

theorem core_stock_size (i : Fin (N I t ρ)) : t < I.size (stock I t ρ i) :=
  (Finset.mem_filter.mp (site_mem I t ρ i)).2

theorem core_type_fixed (π : CoreFiber I t ρ) (i : Label I) : t < I.size (π.val i) ↔ i ∈ coreSites I t ρ := by
  by_cases h : i ∈ coreSites I t ρ
  · have hf := (frozen_inclusion _ _ π i h)
    have hs := (Finset.mem_filter.mp hf).2
    rw [Equiv.apply_symm_apply] at hs
    exact ⟨fun _ => h,fun _ => hs⟩
  · rw [π.property i h]
    exact ⟨fun he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,fun hh => (h hh).elim⟩

def cut (k : ℕ) : ℕ :=
  if k=0 then 0 else if hk : k < N I t ρ then (site I t ρ ⟨k,hk⟩).val else I.n

theorem cut_le (k : ℕ) : cut I t ρ k ≤ I.n := by
  unfold cut
  split
  · exact Nat.zero_le _
  · split
    · exact (Fin.isLt _).le
    · exact le_rfl

theorem cut_site (k : ℕ) (i : Fin (N I t ρ)) : (site I t ρ i).val < cut I t ρ k ↔ i.val < k := by
  unfold cut
  by_cases h0 : k=0
  · rw [if_pos h0,h0]
    simp
  · rw [if_neg h0]
    split
    · rename_i hk
      exact (site I t ρ).strictMono.lt_iff_lt (a := i) (b := ⟨k,hk⟩)
    · rename_i hk
      exact ⟨fun _ => i.isLt.trans_le (Nat.le_of_not_gt hk),fun _ => (site I t ρ i).isLt⟩

theorem cut_mono : Monotone (cut I t ρ) := by
  intro i j h
  by_cases hi : i=0
  · simp [cut,hi]
  · have hj : j ≠ 0 := fun he => hi (Nat.eq_zero_of_le_zero (he ▸ h))
    simp only [cut,if_neg hi,if_neg hj]
    by_cases hjN : j < N I t ρ
    · have hiN := h.trans_lt hjN
      simp only [dif_pos hiN,dif_pos hjN]
      exact (site I t ρ).strictMono.monotone (show (⟨i,hiN⟩ : Fin (N I t ρ)) ≤ ⟨j,hjN⟩ from h)
    · simp only [dif_neg hjN]
      split
      · exact (Fin.isLt _).le
      · exact le_rfl

def future (k : ℕ) : Finset (Fin (N I t ρ)) := Finset.univ.filter (fun i => k ≤ i.val)
def remainingSites (k : ℕ) : Finset (Label I) := (future I t ρ k).map (site I t ρ).toEmbedding

def interval (a b : ℕ) : Finset (Fin (N I t ρ)) := (future I t ρ a).filter (fun j => j.val < b)
def intervalSites (a b : ℕ) : Finset (Label I) := (interval I t ρ a b).map (site I t ρ).toEmbedding

def physicalInterval (a b : ℕ) : List (Label I) :=
  ((List.finRange I.n).take (cut I t ρ b)).drop (cut I t ρ a)

theorem mem_physicalInterval (a b : ℕ) (i : Label I) :
    i ∈ physicalInterval I t ρ a b ↔ cut I t ρ a ≤ i.val ∧ i.val < cut I t ρ b := by
  unfold physicalInterval
  have hb : cut I t ρ b ≤ I.n := cut_le I t ρ b
  have hlen : (((List.finRange I.n).take (cut I t ρ b)).drop (cut I t ρ a)).length = cut I t ρ b-cut I t ρ a := by
    simp [List.length_take,Nat.min_eq_left hb]
  constructor
  · intro hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    have hj : j.val < cut I t ρ b-cut I t ρ a := by rw [← hlen]; exact j.isLt
    simp only [List.get_eq_getElem,List.getElem_drop,List.getElem_take,List.getElem_finRange,Fin.coe_cast]
    omega
  · rintro ⟨ha,hb'⟩
    let j : Fin (((List.finRange I.n).take (cut I t ρ b)).drop (cut I t ρ a)).length :=
      ⟨i.val-cut I t ρ a, by rw [hlen]; omega⟩
    refine List.mem_iff_get.mpr ⟨j,Fin.ext ?_⟩
    simp only [List.get_eq_getElem,List.getElem_drop,List.getElem_take,List.getElem_finRange,Fin.coe_cast,j]
    omega

theorem mem_intervalSites (a b : ℕ) (i : Label I) :
    i ∈ intervalSites I t ρ a b ↔ i ∈ coreSites I t ρ ∧ i ∈ physicalInterval I t ρ a b := by
  unfold intervalSites interval future
  rw [mem_physicalInterval]
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hlo := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hhi := (Finset.mem_filter.mp hj).2
    exact ⟨site_mem I t ρ j,Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hlo ((cut_site I t ρ a j).mp h)),(cut_site I t ρ b j).mpr hhi⟩
  · rintro ⟨hC,ha,hb⟩
    have he : i ∈ Set.range (site I t ρ) := by
      rw [site,Finset.range_orderEmbOfFin]
      exact hC
    obtain ⟨j,rfl⟩ := he
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge ha ((cut_site I t ρ a j).mpr h))⟩,(cut_site I t ρ b j).mp hb⟩,rfl⟩

theorem interval_card {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N I t ρ) :
    (interval I t ρ a b).card = b-a := by
  let P (k : ℕ) := (Finset.univ : Finset (Fin (N I t ρ))).filter (fun j => j.val < k)
  have hsub : P a ⊆ P b := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans_le hab⟩
  have he : interval I t ρ a b = P b \ P a := by
    ext i
    simp only [interval,future,P,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,not_lt,and_comm]
  rw [he,Finset.card_sdiff_of_subset hsub,prefix_indices_card _ _ hb,prefix_indices_card _ _ (hab.trans hb)]

theorem physicalInterval_sorted (a b : ℕ) : (physicalInterval I t ρ a b).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange I.n).sublist (((List.drop_sublist _ _).trans (List.take_sublist _ _)))

theorem coreWord_filter (π : CoreFiber I t ρ) (a b : ℕ) :
    ((physicalInterval I t ρ a b).map (I.size ∘ π.val)).filter (fun x => decide (t<x)) =
      (List.ofFn ((intervalSites I t ρ a b).orderEmbOfFin rfl)).map (I.size ∘ π.val) := by
  rw [List.filter_map,← sorted_positions_filter _ _ (physicalInterval_sorted I t ρ a b) (fun i hi => (mem_intervalSites I t ρ a b i).mp hi |>.2)]
  congr 1
  apply List.filter_congr
  intro i hi
  have h : (t < I.size (π.val i)) ↔ i ∈ intervalSites I t ρ a b := by
    rw [mem_intervalSites,core_type_fixed I t ρ π i]
    exact ⟨fun h => ⟨h,hi⟩,And.left⟩
  by_cases he : t < I.size (π.val i)
  · exact (decide_eq_true he).trans (decide_eq_true (h.mp he)).symm
  · exact (decide_eq_false he).trans (decide_eq_false (fun x => he (h.mpr x))).symm

end CoreCalendar
end
end BFAsymptotic
