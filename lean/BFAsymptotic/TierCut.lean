import BFAsymptotic.TierTrace

namespace BFAsymptotic.TierKey
open LiveLayerBox

noncomputable section

/-- Raw observable at each physical prefix. Closed boxes remain in cost. -/
def observation (p : LayerScale) (w : List LayerLetter) (i : ℕ) : ℕ × Multiset CoarseAtom :=
  let t := (w.take i).foldl Lifted.next (Lifted.empty p)
  (t.full.length,(t.live.map atomClass : Multiset CoarseAtom))

theorem observation_rename (p q : LayerScale) (R : Renaming) (w : List LayerLetter)
    (hw : ∀ a ∈ w, R.letterOn a) (i : ℕ) : observation p w i = observation q (w.map R.letter) i := by
  obtain ⟨h₁,h₂⟩ := Lifted.prefix_observation_rename p q R w hw i
  unfold observation
  apply Prod.ext
  · simpa only [Lifted.fold_shared] using h₁
  · exact h₂

def recordFlag : CoarseAtom → Prop
  | .mixed | .outerPair | .single .outerSmall | .single .outerLarge => True
  | _ => False

def records (s : Multiset CoarseAtom) : ℕ := (@Multiset.filter _ recordFlag (Classical.decPred _) s).card

def isCut (limit : ℕ) (p : LayerScale) (w : List LayerLetter) (i : ℕ) : Prop :=
  0 < i ∧ i ≤ w.length ∧
    (i = w.length ∨ (observation p w i).2 = 0 ∨ limit < records (observation p w i).2)

/-- This is the first positive hit of the cutoff predicates, or the end
of the fixed arrival word. No time-zero reset is counted as a return. -/
def cutTime (limit : ℕ) (p : LayerScale) (w : List LayerLetter) : ℕ :=
  if h : w = [] then 0 else
    @Nat.find (isCut limit p w) (Classical.decPred _) ⟨w.length,List.length_pos_iff.mpr h,le_rfl,Or.inl rfl⟩

theorem cutTime_rename (limit : ℕ) (p q : LayerScale) (R : Renaming) (w : List LayerLetter)
    (hw : ∀ a ∈ w, R.letterOn a) : cutTime limit p w = cutTime limit q (w.map R.letter) := by
  classical
  have he : isCut limit p w = isCut limit q (w.map R.letter) := by
    funext i
    unfold isCut
    rw [observation_rename p q R w hw i,List.length_map]
  by_cases h : w = []
  · simp [cutTime,h]
  · unfold cutTime
    rw [dif_neg h,dif_neg (by simpa using h)]
    have hh : (⟨isCut limit p w, ⟨w.length,List.length_pos_iff.mpr h,le_rfl,Or.inl rfl⟩⟩ : {g : ℕ → Prop // ∃ i, g i}) =
        ⟨isCut limit q (w.map R.letter),⟨(w.map R.letter).length,by simpa using List.length_pos_iff.mpr h,le_rfl,Or.inl rfl⟩⟩ := Subtype.ext he
    exact congrArg (fun f : {g : ℕ → Prop // ∃ i, g i} => @Nat.find f.val (Classical.decPred _) f.property) hh

/-- The horizon is `w.length`. Any fixed settlement as a function of the
coarse inventory yields a weak-order-invariant signed cutoff statistic. -/
def cutoffScore (limit : ℕ) (p : LayerScale) (settle : Multiset CoarseAtom → ℚ) (c : ℚ)
    (w : List LayerLetter) : ℚ :=
  let t := cutTime limit p w
  let ob := observation p w t
  ob.1 - c*t + settle ob.2

theorem cutoff_score_rename (limit : ℕ) (p q : LayerScale) (R : Renaming)
    (settle : Multiset CoarseAtom → ℚ) (c : ℚ) (w : List LayerLetter)
    (hw : ∀ a ∈ w, R.letterOn a) :
    cutoffScore limit p settle c w = cutoffScore limit q settle c (w.map R.letter) := by
  dsimp only [cutoffScore]
  rw [← cutTime_rename limit p q R w hw,observation_rename p q R w hw]

end
end BFAsymptotic.TierKey
