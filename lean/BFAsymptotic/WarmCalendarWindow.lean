import BFAsymptotic.WarmBlockWords

namespace BFAsymptotic.WarmClock

noncomputable section
variable {A : Type*} {m u : ℕ}

namespace CausalPolicy

/-- Cut just before the next regular item; the final cut is after the
entire trace. External actions between blocks remain in the replay. -/
def regularCut (P : CausalPolicy A m u) (k : ℕ) : ℕ :=
  if hk : k < m then (P.calendar (.inl ⟨k,hk⟩)).val else m+u

theorem regularCut_le (P : CausalPolicy A m u) (k : ℕ) : P.regularCut k ≤ m+u := by
  unfold regularCut
  split
  · exact (Fin.isLt _).le
  · exact le_rfl

theorem lt_regularCut (P : CausalPolicy A m u) (k : ℕ) (j : Fin m) :
    (P.calendar (.inl j)).val < P.regularCut k ↔ j.val < k := by
  unfold regularCut
  split
  · rename_i hk
    exact P.chronological.lt_iff_lt (a := j) (b := ⟨k,hk⟩)
  · rename_i hk
    exact ⟨fun _ => j.isLt.trans_le (Nat.le_of_not_gt hk),fun _ => (P.calendar (.inl j)).isLt⟩

theorem regularCut_mono (P : CausalPolicy A m u) : Monotone P.regularCut := by
  intro k l hkl
  by_cases hk : k < m
  · by_cases hl : l < m
    · simp only [regularCut,dif_pos hk,dif_pos hl]
      exact P.chronological.monotone (show (⟨k,hk⟩ : Fin m) ≤ ⟨l,hl⟩ from hkl)
    · simp only [regularCut,dif_neg hl]
      exact P.regularCut_le k
  · have hl : ¬ l < m := fun hh => hk (lt_of_le_of_lt hkl hh)
    simp only [regularCut,dif_neg hk,dif_neg hl,le_refl]

/-- Deterministic block of h regular arrivals immediately after k revealed
regular labels. No state or opening affects these cut locations. -/
def regularWindow (P : CausalPolicy A m u) (k h : ℕ) (hk : k+h ≤ m) : BlockWindow P h where
  start := P.regularCut k
  stop := P.regularCut (k+h)
  site := ⟨fun j => ⟨k+j.val,by omega⟩,fun i j eq => Fin.ext (by
    have he : k+i.val = k+j.val := congrArg Fin.val eq
    omega)⟩
  ordered := fun i j h => by change k+i.val < k+j.val; exact Nat.add_lt_add_left h k
  sites := by
    intro i
    constructor
    · intro ⟨hs,ht⟩
      have hk' : k ≤ i.val := Nat.le_of_not_gt fun hi => not_lt_of_ge hs ((P.lt_regularCut k i).mpr hi)
      have hh : i.val < k+h := (P.lt_regularCut (k+h) i).mp ht
      exact ⟨⟨i.val-k,by omega⟩,Fin.ext (by change k+(i.val-k) = i.val; omega)⟩
    · rintro ⟨j,rfl⟩
      constructor
      · apply Nat.le_of_not_gt
        intro he
        have hl := (P.lt_regularCut k _).mp he
        change k+j.val < k at hl
        omega
      · apply (P.lt_regularCut (k+h) _).mpr
        change k+j.val < k+h
        omega

end CausalPolicy
end
end BFAsymptotic.WarmClock
