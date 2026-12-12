import BFShared.Mean

namespace BFShared

noncomputable section

def relabel (I : Instance) (τ : Order I) : Instance where
  n := I.n
  n_pos := I.n_pos
  size := I.size ∘ τ
  size_pos := fun i => I.size_pos (τ i)
  size_le_one := fun i => I.size_le_one (τ i)

private theorem rowLoad_relabel (I : Instance) (τ : Order I) {b : ℕ}
    (f : Label I → Fin b) (j : Fin b) :
    rowLoad (relabel I τ) (f ∘ τ) j = rowLoad I f j := by
  simp only [rowLoad, Finset.sum_filter, relabel, Function.comp_apply]
  exact Equiv.sum_comp τ (fun i => if f i = j then I.size i else 0)

theorem feasible_relabel (I : Instance) (τ : Order I) (b : ℕ) :
    Feasible (relabel I τ) b ↔ Feasible I b := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f ∘ τ.symm, fun j => ?_⟩
    rw [← rowLoad_relabel I τ]
    convert hf j using 2
    ext i
    simp
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ τ, fun j => (rowLoad_relabel I τ f j).trans_le (hf j)⟩

theorem opt_relabel (I : Instance) (τ : Order I) : opt (relabel I τ) = opt I := by
  apply le_antisymm
  · exact (opt_spec _).2.2 _ ((feasible_relabel I τ _).mpr (opt_spec I).2.1)
  · exact (opt_spec _).2.2 _ ((feasible_relabel I τ _).mp (opt_spec (relabel I τ)).2.1)

theorem stateAfter_relabel (I : Instance) (τ : Order I) (π : Order (relabel I τ)) (t : ℕ) :
    stateAfter (relabel I τ) π t = stateAfter I (π.trans τ) t := by
  simp only [stateAfter, word, List.map_take, List.map_ofFn]
  rfl

/-- SH-RELABEL. The relabeling bijection on arrivals is right composition by `τ`. -/
theorem ratio_relabel (I : Instance) (τ : Order I) : ratio (relabel I τ) = ratio I := by
  classical
  let e : Order (relabel I τ) ≃ Order I :=
    { toFun := fun π => π.trans τ
      invFun := fun π => π.trans τ.symm
      left_inv := fun π => Equiv.ext fun j => τ.symm_apply_apply (π j)
      right_inv := fun π => Equiv.ext fun j => τ.apply_symm_apply (π j) }
  have hsum : (∑ π : Order (relabel I τ), (bins (relabel I τ) π : ℝ)) = ∑ π : Order I, (bins I π : ℝ) := by
    apply Fintype.sum_equiv e
    intro π
    change ((stateAfter (relabel I τ) π I.n).length : ℝ) = (stateAfter I (π.trans τ) I.n).length
    rw [stateAfter_relabel]
  have hn : (relabel I τ).n = I.n := rfl
  simp only [ratio, expectedBins, opt_relabel, permMean, hsum, perm_card, hn]

end

end BFShared
