import BFAsymptotic.ThresholdActualHead

namespace BFAsymptotic
open BFShared
open scoped Classical

noncomputable section

/-- Bound opening counts on the actual block clock by the number of
arrivals allowed to open. All members of the word, not only big ones,
still execute the original shared step. -/
theorem block_added_le_allowed (s : State) (xs : List ℝ) (P : ℝ → Prop)
    (h : ∀ i : Fin xs.length, target (blockFrame s xs i.val) (xs.get i) = none → P (xs.get i)) :
    (runFrom s xs).length-s.length ≤ (xs.filter (fun x => decide (P x))).length := by
  have hh (k : ℕ) (hk : k ≤ xs.length) :
      (blockFrame s xs k).length ≤ s.length+((xs.take k).filter (fun x => decide (P x))).length := by
    induction k with
    | zero => simp [blockFrame,runFrom]
    | succ k ih =>
      let j : Fin xs.length := ⟨k,Nat.lt_of_succ_le hk⟩
      have hp := ih (Nat.le_of_succ_le hk)
      have hs := blockFrame_succ s xs j
      change blockFrame s xs (k+1) = step (blockFrame s xs k) (xs.get j) at hs
      rw [hs,List.take_succ_eq_append_getElem j.isLt,List.filter_append,List.length_append]
      cases ht : target (blockFrame s xs k) (xs.get j) with
      | none =>
        have hf := h j ht
        change (step (blockFrame s xs k) (xs.get j)).length ≤ s.length +
          (((xs.take k).filter (fun x => decide (P x))).length + ([xs.get j].filter (fun x => decide (P x))).length)
        simp only [step,ht,List.length_append,List.filter_cons,decide_eq_true hf,if_true,List.filter_nil,List.length_cons,List.length_nil]
        omega
      | some i => simp only [step,ht,List.length_set,j]; omega
  have he := hh xs.length le_rfl
  rw [blockFrame_final,List.take_of_length_le le_rfl] at he
  omega

/-- Every replacement cost is in [0,h] on the original history fiber;
the high path uses existence of a fixed-band survivor and the low path
runs a word of length h. -/
theorem RealBlockWindow.alternative_range {I : Instance} {t : ℝ} {T : Finset (Label I)} {ρ : Order I}
    (W : RealBlockWindow I t T ρ) (δ : ℝ) (hd : 0 < δ) (ht : 0 < t) (s : State) (π : HeadFiber I T ρ) :
    0 ≤ W.alternative δ s π.val ∧ W.alternative δ s π.val ≤ W.ordinary.card := by
  by_cases hH : W.high δ s
  · obtain ⟨lo,hi,hlo,_,_,hs⟩ := W.real_high_band δ hd ht s (fun _ => 0) (fun _ => by norm_num) hH
    obtain ⟨p,hp,hquiet⟩ := hs π
    have hbound := block_added_le_allowed s (W.word π.val) (fun x => t<x) (fun i hopen => by
      by_contra H
      have hw : (W.word π.val).get i ≤ lo := (le_of_not_gt H).trans hlo
      have Hlen : s.length ≤ (blockFrame s (W.word π.val) i.val).length := by
        have he := frame_reach s (W.word π.val) (fun x hx => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact (I.size_pos _).le)
          (show 0 ≤ i.val from Nat.zero_le _)
        exact (warm_reach_extends he).1
      let j := p.castLE Hlen
      have he := survivor_load s (W.word π.val) p i.val i.isLt.le hquiet
      have hlt : p.val < (blockFrame s (W.word π.val) i.val).length := j.isLt
      have hEq : (blockFrame s (W.word π.val) i.val).get j = s.get p := by
        simpa only [loadAt,List.getElem?_eq_getElem hlt,Option.getD_some,List.get_eq_getElem] using he
      have hfit := (target_eq_none_iff _ _).mp hopen j
      rw [hEq] at hfit
      linarith only [hfit,hp.1,hw])
    rw [W.filter_core π,List.length_map,List.length_ofFn] at hbound
    simp only [RealBlockWindow.alternative,if_pos hH]
    exact ⟨Nat.cast_nonneg _,by change (↑((runFrom s (W.word π.val)).length-s.length):ℝ) ≤ _; exact_mod_cast hbound⟩
  · let l := (List.ofFn (W.ordinary.orderEmbOfFin rfl)).map (I.size ∘ π.val)
    have hbound := block_added_le_allowed s l (fun _ => True) (fun _ _ => trivial)
    simp only [decide_true,List.filter_true,List.length_map,List.length_ofFn,l] at hbound
    simp only [RealBlockWindow.alternative,if_neg hH,physicalAdded]
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hbound⟩

end
end BFAsymptotic
