import BFAsymptotic.ThresholdFewCore

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section
namespace CoreCalendar
variable (I : Instance) (t : ℝ) (ρ : Order I)

theorem count_positions_eq : N I t ρ = coreCount I.size t := by
  have he : (coreSites I t ρ).map ρ.toEmbedding = Finset.univ.filter (fun i => t < I.size i) := by
    ext i
    simp [coreSites,Finset.mem_map_equiv]
  change (coreSites I t ρ).card = _
  rw [← Finset.card_map ρ.toEmbedding,he]
  rfl

/-- The h-th core cut follows exactly h core labels, not h items of the
physical word. This includes the complete and empty boundaries. -/
theorem prefix_core_count (π : CoreFiber I t ρ) (a : ℕ) (ha : a ≤ N I t ρ) :
    permPrefix (markScore (fun i => t < I.size i)) (cut I t ρ a) π.val = (a:ℝ) := by
  let T := Finset.univ.filter (fun j : Label I => j.val < cut I t ρ a ∧ t < I.size (π.val j))
  have he : permPrefix (markScore (fun i => t < I.size i)) (cut I t ρ a) π.val = (T.card:ℝ) := by
    unfold permPrefix markScore
    have h (i : Label I) : (if i.val < cut I t ρ a then (if t < I.size (π.val i) then (1:ℝ) else 0) else 0) =
        if i.val < cut I t ρ a ∧ t < I.size (π.val i) then 1 else 0 := by
      by_cases hi : i.val < cut I t ρ a <;> simp only [hi,true_and,false_and,if_true,if_false]
    simp only [h,Finset.sum_boole,T]
  have hc : T = ((Finset.univ : Finset (Fin (N I t ρ))).filter (fun i => i.val < a)).map (site I t ρ).toEmbedding := by
    ext i
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp h).2
      have hmem : i ∈ coreSites I t ρ := (core_type_fixed I t ρ π i).mp h₂
      have h' : i ∈ Set.range (site I t ρ) := by rw [site,Finset.range_orderEmbOfFin]; exact hmem
      obtain ⟨j,rfl⟩ := h'
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cut_site I t ρ a j).mp h₁⟩,rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cut_site I t ρ a j).mpr (Finset.mem_filter.mp hj).2,
        (core_type_fixed I t ρ π _).mpr (site_mem I t ρ j)⟩
  rw [he,hc,Finset.card_map,prefix_indices_card _ _ ha]

def volPeak (π : CoreFiber I t ρ) : ℝ := permPrefixPeak (volumeBridgeScore I.size t) π.val

theorem volPeak_nonneg (π : CoreFiber I t ρ) : 0 ≤ volPeak I t ρ π := by
  have h : |permPrefix (volumeBridgeScore I.size t) 0 π.val| ≤ volPeak I t ρ π :=
    Finset.le_sup' (fun i : Fin (I.n+1) => |permPrefix (volumeBridgeScore I.size t) i.val π.val|) (Finset.mem_univ (⟨0,Nat.succ_pos _⟩ : Fin (I.n+1)))
  exact (abs_nonneg _).trans h

private theorem prefix_volume_identity (π : CoreFiber I t ρ) (a : ℕ) (ha : a ≤ N I t ρ) :
    permPrefix (volumeBridgeScore I.size t) (cut I t ρ a) π.val =
      (stateAfter I π.val (cut I t ρ a)).sum-volume I/(N I t ρ:ℝ)*(a:ℝ) := by
  let k := cut I t ρ a
  have hx : totalVolume I.size = volume I := rfl
  have h (i : Label I) : (if i.val < k then volumeBridgeScore I.size t (π.val i) else 0) =
      (if i.val < k then I.size (π.val i) else 0)-volume I/(N I t ρ:ℝ)*(if i.val < k then markScore (fun j => t < I.size j) (π.val i) else 0) := by
    by_cases hi : i.val < k
    · simp only [if_pos hi,volumeBridgeScore,count_positions_eq I t ρ,hx]
    · simp only [if_neg hi,mul_zero,sub_zero]
  change permPrefix (volumeBridgeScore I.size t) k π.val = _
  conv_lhs => unfold permPrefix
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum]
  change permPrefix I.size k π.val-volume I/(N I t ρ:ℝ)*permPrefix (markScore (fun j => t < I.size j)) k π.val = _
  rw [prefix_core_count I t ρ π a ha,prefix_score_sum I π _ k (cut_le I t ρ a),(prefix_invariant I π.val k).2]

theorem head_volume_error (π : CoreFiber I t ρ) (a : ℕ) (ha : a ≤ N I t ρ) :
    |(stateAfter I π.val (cut I t ρ a)).sum-volume I/(N I t ρ:ℝ)*(a:ℝ)| ≤ volPeak I t ρ π := by
  rw [← prefix_volume_identity I t ρ π a ha]
  exact Finset.le_sup' (fun i : Fin (I.n+1) => |permPrefix (volumeBridgeScore I.size t) i.val π.val|)
    (Finset.mem_univ (⟨cut I t ρ a,Nat.lt_succ_of_le (cut_le I t ρ a)⟩ : Fin (I.n+1)))

private theorem interval_sum_volume (π : CoreFiber I t ρ) (a b : ℕ) (hab : a ≤ b) :
    ((physicalInterval I t ρ a b).map (I.size ∘ π.val)).sum =
      (stateAfter I π.val (cut I t ρ b)).sum-(stateAfter I π.val (cut I t ρ a)).sum := by
  let x := cut I t ρ a
  let y := cut I t ρ b
  have le : x ≤ y := cut_mono I t ρ hab
  have hword : word I π.val = (List.finRange I.n).map π.val := by simp only [word,List.finRange,List.map_ofFn,Function.comp_def]
  have hs : (word I π.val).take y = (word I π.val).take x ++ (((word I π.val).take y).drop x) := by
    conv_lhs => rw [← List.take_append_drop x ((word I π.val).take y),List.take_take,Nat.min_eq_left le]
  rw [(prefix_invariant I π.val (cut I t ρ b)).2,(prefix_invariant I π.val (cut I t ρ a)).2]
  change _ = (((word I π.val).take y).map I.size).sum - (((word I π.val).take x).map I.size).sum
  rw [hs,List.map_append,List.sum_append]
  simp only [hword,physicalInterval,← List.map_take,← List.map_drop,List.map_map]
  ring

theorem interval_volume_bound (π : CoreFiber I t ρ) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N I t ρ) :
    ((physicalInterval I t ρ a b).map (I.size ∘ π.val)).sum ≤ volume I/(N I t ρ:ℝ)*((b-a:ℕ):ℝ)+2*volPeak I t ρ π := by
  rw [interval_sum_volume I t ρ π a b hab,Nat.cast_sub hab]
  have h₁ := (abs_le.mp (head_volume_error I t ρ π b hb)).2
  have h₂ := (abs_le.mp (head_volume_error I t ρ π a (hab.trans hb))).1
  linarith only [h₁,h₂]

end CoreCalendar
end
end BFAsymptotic
