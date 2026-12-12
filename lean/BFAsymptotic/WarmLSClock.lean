import BFAsymptotic.WarmLSReserved
import BFAsymptotic.WarmJointTrials

namespace BFAsymptotic.WarmSampling
open BFShared WarmClock WarmSlots
open scoped Classical

noncomputable section

/-- Embed a reserved LS matching into the same original-clock graph used
by the actual SS trials. `clock` just locates regular arrivals in the
interrupted word; no property of an algorithmic cut is assumed. -/
theorem ls_comparison_clock_edges (J : Instance) (I : Input (Label J)) (π : Order J)
    (clock : Fin J.n → Clock I) (hmono : StrictMono clock)
    (hclock : ∀ j, I.action (clock j) = .regular (π j)) (hsize : ∀ a, I.size a = J.size a)
    (reserved : Finset (Label J)) (k : ℕ) (s d : Fin k ↪ Label J)
    (hf : ∀ j, 1/2 < J.size (s j) ∧ J.size (d j) ≤ 1/2 ∧ d j ∈ reserved ∧
      π.symm (s j) < π.symm (d j) ∧ J.size (s j)+J.size (d j) ≤ 1) :
    ∃ E : Finset (Clock I × Clock I), E.card = k ∧ NoReuse I E ∧
      ∀ b t, (b,t) ∈ E → LargeRelease I b ∧ Eligible reserved true I t ∧
        ∃ a, SmallAt I t a ∧ Fits (fullSlots I) b (I.labelRequest t a) := by
  let sb (j : Fin k) := clock (π.symm (s j))
  let dt (j : Fin k) := clock (π.symm (d j))
  have hsb : Function.Injective sb := hmono.injective.comp (π.symm.injective.comp s.injective)
  have hdt : Function.Injective dt := hmono.injective.comp (π.symm.injective.comp d.injective)
  let f : Fin k ↪ (Clock I × Clock I) := ⟨fun j => (sb j,dt j),fun _ _ he => hsb (congrArg Prod.fst he)⟩
  let E := Finset.univ.map f
  have hm (b t : Clock I) (h : (b,t) ∈ E) : ∃ j, sb j = b ∧ dt j = t := by
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
    exact ⟨j,congrArg Prod.fst he,congrArg Prod.snd he⟩
  refine ⟨E,by simp [E],⟨?_,?_⟩,?_⟩
  · intro b t u ht hu
    obtain ⟨i,hi₁,hi₂⟩ := hm b t ht
    obtain ⟨j,hj₁,hj₂⟩ := hm b u hu
    rw [← hi₂,← hj₂,hsb (hi₁.trans hj₁.symm)]
  · intro b c t hb hc
    obtain ⟨i,hi₁,hi₂⟩ := hm b t hb
    obtain ⟨j,hj₁,hj₂⟩ := hm c t hc
    rw [← hi₁,← hj₁,hdt (hi₂.trans hj₂.symm)]
  · intro b t ht
    obtain ⟨j,hb,ht⟩ := hm b t ht
    subst b; subst t
    obtain ⟨hL,hS,hR,hlt,hfit⟩ := hf j
    have hs' : I.action (sb j) = .regular (s j) := by simp [sb,hclock]
    have hd' : I.action (dt j) = .regular (d j) := by simp [dt,hclock]
    have hLs : 1/2 < I.size (s j) := by rw [hsize]; exact hL
    have hSm : SmallAt I (dt j) (d j) := ⟨hd',by rw [hsize]; exact hS⟩
    refine ⟨⟨s j,hs',hLs⟩,⟨d j,hSm,by simp [hR]⟩,d j,hSm,?_⟩
    simp only [Fits,fullSlots,hs',if_pos hLs,Input.labelRequest]
    exact ⟨hmono hlt,by rw [hsize,hsize]; linarith only [hfit]⟩

/-- The theorem producing the LS score already supplies comparison
edges for every lawful interleaving of the real regular order. -/
theorem reserved_LS_mean_on_clock (J : Instance) (a : ℕ) (W : ReservedRows J a)
    (hL : ∀ j, 1/2 < J.size (W.big j)) (hS : ∀ j, J.size (W.small j) ≤ 1/2)
    (reserved : Finset (Label J)) (hr : ∀ j, W.small j ∈ reserved) :
    ∃ X : Order J → ℕ,
      (a:ℝ)-mean (fun π : Order J => (X π:ℝ)) ≤ 20*(1+(a:ℝ)^(2/3:ℝ)) ∧
      ∀ (π : Order J) (I : Input (Label J)) (clock : Fin J.n → Clock I),
        StrictMono clock → (∀ j, I.action (clock j) = .regular (π j)) → (∀ i, I.size i = J.size i) →
        ∃ E : Finset (Clock I × Clock I), E.card = X π ∧ NoReuse I E ∧
          ∀ b t, (b,t) ∈ E → LargeRelease I b ∧ Eligible reserved true I t ∧
            ∃ c, SmallAt I t c ∧ Fits (fullSlots I) b (I.labelRequest t c) := by
  obtain ⟨X,hX,hmean⟩ := reserved_LS_mean J a W
  refine ⟨X,hmean,?_⟩
  intro π I clock hmono hclock hsize
  obtain ⟨s,d,hf⟩ := hX π
  apply ls_comparison_clock_edges J I π clock hmono hclock hsize reserved _ s d
  intro j
  obtain ⟨⟨i,hi⟩,⟨l,hl⟩,ht,hc⟩ := hf j
  exact ⟨hi ▸ hL i,hl ▸ hS l,hl ▸ hr l,ht,hc⟩

end
end BFAsymptotic.WarmSampling
