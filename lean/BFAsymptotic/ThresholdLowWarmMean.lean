import BFAsymptotic.ThresholdWarmCalendar

namespace BFAsymptotic
open BFShared WarmSampling
open scoped Classical

noncomputable section

private def emptyCalendar (m : ℕ) : BandCalendar m 0 :=
  ⟨finSumFinEquiv,fun _ _ h => h,fun _ => [],Fin.elim0⟩

private theorem emptyCalendar_item (J : Instance) (π : Order J) (i : Fin J.n) :
    (emptyCalendar J.n).physicalItem J.size π ⟨i.val,i.isLt⟩ = J.size (π i) := by
  have he : (emptyCalendar J.n).slots (.inl i) = ⟨i.val,i.isLt⟩ := Fin.ext rfl
  unfold BandCalendar.physicalItem
  rw [← he,Equiv.symm_apply_apply]
  rfl

private theorem emptyCalendar_frame (J : Instance) (s : State) (π : Order J) (k : ℕ) (hk : k ≤ J.n) :
    (emptyCalendar J.n).physicalBeforeGap s J.size π k = blockFrame s (List.ofFn (fun i => J.size (π i))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < J.n := Nat.lt_of_succ_le hk
    have hk0 : k < J.n+0 := by exact hk'
    let i : Fin J.n := ⟨k,hk'⟩
    let a : Fin (List.ofFn (fun i => J.size (π i))).length := ⟨k,by simpa using hk'⟩
    have he := blockFrame_succ s (List.ofFn (fun i => J.size (π i))) a
    change blockFrame s (List.ofFn (fun i => J.size (π i))) (k+1) = step _ _ at he
    rw [BandCalendar.physicalBeforeGap,dif_pos hk0,ih hk'.le,he]
    have hs := emptyCalendar_item J π i
    change (emptyCalendar J.n).physicalItem J.size π ⟨k,hk0⟩ = J.size (π i) at hs
    rw [hs]
    simp only [emptyCalendar,runFrom,List.foldl_nil,List.get_eq_getElem,List.getElem_ofFn]
    rfl

/-- The low-inventory substitute can always be priced, even for the
paths where the actual low block interferes and the substitute will not
be used. This is the original BF replay of only the retained labels. -/
theorem low_core_replay_mean (J : Instance) (s : State) (hs : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1) :
    permMean J (fun π => (((runFrom s (List.ofFn (fun i => J.size (π i)))).length-s.length:ℕ):ℝ)) ≤
      (13/10:ℝ)*restrictedCost J Finset.univ+272*(1+(J.n:ℝ)^(7/8:ℝ)) := by
  have h := BandCalendar.high_warm_mean J (emptyCalendar J.n) s 0 hs (fun i => J.size_pos i)
    (fun i => i.elim0) (fun _ _ => .nil _)
  have he (π : Order J) : (emptyCalendar J.n).physicalBeforeGap s J.size π (J.n+0) = runFrom s (List.ofFn (fun i => J.size (π i))) := by
    rw [Nat.add_zero,emptyCalendar_frame J s π J.n le_rfl]
    simpa only [List.length_ofFn] using blockFrame_final s (List.ofFn (fun i => J.size (π i)))
  let cost (z : State) : ℝ := (z.length-s.length:ℕ)
  have H : (fun π : Order J => cost ((emptyCalendar J.n).physicalBeforeGap s J.size π (J.n+0))) =
      (fun π : Order J => cost (runFrom s (List.ofFn (fun i => J.size (π i))))) :=
    funext (fun π => congrArg cost (he π))
  change (permMean J fun π => cost ((emptyCalendar J.n).physicalBeforeGap s J.size π (J.n+0))) ≤ _ at h
  rw [H] at h
  simpa only [cost,Nat.cast_zero,mul_zero,add_zero] using h

end
end BFAsymptotic
