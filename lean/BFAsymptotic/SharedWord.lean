import BFShared

namespace BFAsymptotic

/-- L4-WORD. A label lift has the cost of its size word under the shared run. -/
theorem bins_of_size_word (I : BFShared.Instance) (w : BFShared.Label I → ℝ)
    (π : BFShared.Order I) (h : ∀ j, I.size (π j) = w j) :
    BFShared.bins I π = (BFShared.runFrom [] (List.ofFn w)).length := by
  have len : (BFShared.word I π).length ≤ I.n := by simp [BFShared.word]
  have hw : (BFShared.word I π).map I.size = List.ofFn w := by
    rw [BFShared.word, List.map_ofFn]
    exact congrArg List.ofFn (funext h)
  simp only [BFShared.bins, BFShared.stateAfter, List.take_of_length_le len, hw]

end BFAsymptotic
