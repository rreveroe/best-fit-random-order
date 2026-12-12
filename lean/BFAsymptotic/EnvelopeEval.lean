import BFAsymptotic.EnvelopeActions

namespace BFAsymptotic

/-- Computable actions for a supplied list of atoms. The representation
may contain duplicate atoms; using all list occurrences covers them. -/
def envelopeEval (a : CoarseLetter) (s : List CoarseAtom) : List (List CoarseAtom × ℕ) :=
  (if s.all (fun c => decide (¬ alwaysFits a c)) then [(CoarseAtom.single a::s,1)] else []) ++
  ((s.filter (fun b => decide (mayFit a b) && s.all (fun c => decide (alwaysFits a c → ¬coarsePrecedes c b)))).flatMap fun b =>
    (coarseAfter b a).map fun out => (s.erase b ++ out.toList,0))

/-- Kernel-friendly evaluator on a finite representative. All soundness
quantifiers refer back to the proved unordered step, including its reward. -/
theorem stock_step_eval_complete (a : CoarseLetter) {source target : EnvelopeStock} {o : ℕ}
    (h : StockStep a source target o) (s : List CoarseAtom) (hs : (s : EnvelopeStock) = source) :
    ∃ u, (u,o) ∈ envelopeEval a s ∧ (u : EnvelopeStock) = target := by
  cases h with
  | openBin ho =>
    refine ⟨.single a::s,?_,?_⟩
    swap
    · change .single a ::ₘ (s : EnvelopeStock) = .single a ::ₘ source
      rw [hs]
    unfold envelopeEval
    apply List.mem_append_left
    have hh : s.all (fun c => decide (¬ alwaysFits a c)) = true := by
      apply List.all_eq_true.mpr
      intro c hc
      apply decide_eq_true
      apply ho c
      rw [← hs]
      exact hc
    rw [if_pos hh]
    simp
  | place c out hp ho =>
    refine ⟨s.erase c ++ out.toList, ?_, ?_⟩
    · unfold envelopeEval
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨c,List.mem_filter.mpr ⟨?_,?_⟩, List.mem_map.mpr ⟨out,ho,rfl⟩⟩
      · have hh := hp.1
        rw [← hs] at hh
        exact hh
      · rw [Bool.and_eq_true]
        refine ⟨decide_eq_true hp.2.1, List.all_eq_true.mpr fun d hd => decide_eq_true ?_⟩
        apply hp.2.2 d
        rw [← hs]
        exact hd
    · rw [← Multiset.coe_add, ← Multiset.coe_erase, hs]

end BFAsymptotic
