import BFAsymptotic.EnvelopeRefinement

namespace BFAsymptotic
open LiveLayerBox

/-- Retain exactly the outer indices needed to choose the same effective
successor. The order will be used only between boxes of the same phase. -/
inductive TierKey where
  | triple (freeOffset : ℤ)
  | mixed (i : Fin 256)
  | outerPair (i : Fin 256)
  | innerPair (j k : Fin 4)
  | single (a : LayerLetter)
  deriving DecidableEq

namespace TierKey

def ofBox : LiveLayerBox → TierKey
  | .single a => .single a
  | .triple j k l => .triple (-(innerOffset j+innerOffset k+innerOffset l))
  | .mixed i _ => .mixed i
  | .pair (.inner j) (.inner k) => .innerPair j k
  | .pair (.inner _) (.outer i) | .pair (.outer i) (.inner _) => .outerPair i
  | .pair (.outer i) (.outer j) => .outerPair (max i j)

def coarse : TierKey → CoarseAtom
  | .single a => .single (letterClass a)
  | .triple z => .triple z
  | .mixed _ => .mixed
  | .outerPair _ => .outerPair
  | .innerPair j k => .innerPair (min (innerOffset j) (innerOffset k)) (max (innerOffset j) (innerOffset k))

@[simp] theorem coarse_ofBox (b : LiveLayerBox) : (ofBox b).coarse = atomClass b := by
  cases b with
  | pair a b => cases a <;> cases b <;> rfl
  | _ => rfl

/-- Compatibility expressed without the concrete tier offsets. -/
def fits (a : LayerLetter) : TierKey → Prop
  | .single _ => True
  | .triple z => match a with | .small (.inner j) => innerOffset j ≤ z | _ => False
  | .mixed i => match a with | .small (.inner _) => True | .small (.outer j) => j ≤ i | _ => False
  | .innerPair .. => True
  | .outerPair i => match a with | .small _ => True | .large j => i ≤ j

instance (a : LayerLetter) (b : TierKey) : Decidable (fits a b) := by
  cases a with
  | small a => cases a <;> cases b <;> simp only [fits] <;> infer_instance
  | large _ => cases b <;> simp only [fits] <;> infer_instance

private theorem offset_mono (p : LayerScale) {i j : Fin 256} (h : i ≤ j) : p.offset i ≤ p.offset j := by
  rcases lt_or_eq_of_le h with h | rfl
  · linarith only [p.tierGap i j h,(p.tierBounds i).1]
  · rfl

private theorem inner_le_offset (p : LayerScale) (j : Fin 4) (i : Fin 256) :
    p.smallOffset (.inner j) ≤ p.offset i := by
  have h : (innerOffset j : ℝ) ≤ 6 := by
    have hh : innerOffset j ≤ 6 := by revert j; decide
    exact_mod_cast hh
  exact h.trans (by linarith only [(p.tierBounds i).1])

theorem fits_iff (p : LayerScale) (a : LayerLetter) (b : LiveLayerBox) (hb : b.active p) :
    fits a (ofBox b) ↔ p.size a ≤ b.free p := by
  cases b with
  | single b => exact iff_true_intro (p.any_two_fit b a) |>.symm
  | triple j k l =>
    cases a with
    | large i => exact iff_false_intro (not_le_of_gt (p.triple_rejects_large j k l i)) |>.symm
    | small s =>
      cases s with
      | inner t => exact (p.triple_accepts_inner_iff j k l t).symm
      | outer i => exact iff_false_intro (not_le_of_gt (p.triple_rejects_outer j k l i)) |>.symm
  | mixed i b =>
    cases a with
    | large j => exact iff_false_intro (not_le_of_gt (p.mixed_rejects_large i j b)) |>.symm
    | small s =>
      cases s with
      | inner j => exact iff_true_intro (p.mixed_accepts_inner i b j hb) |>.symm
      | outer j => exact (p.mixed_accepts_outer_iff i b j hb).symm
  | pair b c =>
    cases a with
    | small a => cases b <;> cases c <;> exact iff_true_intro (p.pair_accepts_small _ _ a) |>.symm
    | large j =>
      cases b with
      | inner s =>
        cases c with
        | inner t => exact iff_true_intro (p.inner_pair_accepts_large s t j) |>.symm
        | outer i =>
          change i ≤ j ↔ p.size (.large j) ≤ p.pairFree (.inner s) (.outer i)
          have h : p.pairFree (.inner s) (.outer i) = p.pairFree (.outer i) (.inner s) := by unfold LayerScale.pairFree; ring
          rw [h]; exact (p.outer_pair_accepts_large_iff i j (.inner s) (inner_le_offset p s i)).symm
      | outer i =>
        cases c with
        | inner s => exact (p.outer_pair_accepts_large_iff i j (.inner s) (inner_le_offset p s i)).symm
        | outer k =>
          rcases le_total i k with hik | hki
          · have h : p.pairFree (.outer i) (.outer k) = p.pairFree (.outer k) (.outer i) := by unfold LayerScale.pairFree; ring
            simp only [ofBox,max_eq_right hik,fits,free,h]
            exact (p.outer_pair_accepts_large_iff k j (.outer i) (offset_mono p hik)).symm
          · simp only [ofBox,max_eq_left hki,fits,free]
            exact (p.outer_pair_accepts_large_iff i j (.outer k) (offset_mono p hki)).symm

def pairKey : SmallType → SmallType → TierKey
  | .inner j, .inner k => .innerPair j k
  | .outer i, .inner _ | .inner _, .outer i => .outerPair i
  | .outer i, .outer j => .outerPair (max i j)

def mixedKey (i : Fin 256) : SmallType → Option TierKey
  | .inner _ => some (.mixed i)
  | .outer j => if j ≤ i then some (.mixed i) else none

def after : TierKey → LayerLetter → Option TierKey
  | .single (.large i), .small a | .single (.small a), .large i => mixedKey i a
  | .single (.small a), .small b => some (pairKey a b)
  | .innerPair j k, .small (.inner l) =>
      let z := -(innerOffset j+innerOffset k+innerOffset l)
      if -2 ≤ z then some (.triple z) else none
  | _, _ => none

private theorem mixed_after_map (p : LayerScale) (i : Fin 256) (a : SmallType) :
    (keep p (.mixed i a)).map ofBox = mixedKey i a := by
  have h : (.mixed i a : LiveLayerBox).active p ↔ ∀ j, a = .outer j → j ≤ i := by
    cases a with
    | outer j =>
      simpa only [active,free,SmallType.outer.injEq,forall_eq'] using p.mixed_outer_active_iff i j
    | inner j =>
      have hb : innerOffset j ≤ 6 := by revert j; decide
      have hb' : (innerOffset j : ℝ) ≤ 6 := by exact_mod_cast hb
      have ha : (.mixed i (.inner j) : LiveLayerBox).active p := by
        simp only [active,free,LayerScale.mixedFree,LayerScale.minSize,LayerScale.smallOffset]
        linarith only [hb',(p.tierBounds i).1]
      simp [ha]
  cases a with
  | inner j => have ha := h.mpr (by simp); simp [keep, ha, ofBox, mixedKey]
  | outer j =>
    have he : (.mixed i (.outer j) : LiveLayerBox).active p ↔ j ≤ i := by
      simpa only [SmallType.outer.injEq,forall_eq'] using h
    by_cases hj : j ≤ i <;> simp [keep,he,hj,ofBox,mixedKey]

/-- Once the selected key is known, the erased live successor is exact,
not an arbitrary envelope move. -/
theorem after_map (p : LayerScale) (b : LiveLayerBox) (a : LayerLetter) :
    (LiveLayerBox.after p b a).map ofBox = after (ofBox b) a := by
  cases b with
  | triple j k l => rfl
  | mixed i b => rfl
  | single b =>
    cases b with
    | large i => cases a with | large j => rfl | small a => exact mixed_after_map p i a
    | small b =>
      cases a with
      | large i => exact mixed_after_map p i b
      | small a => cases a <;> cases b <;> rfl
  | pair b c =>
    cases b with
    | outer i => cases c <;> cases a <;> rfl
    | inner j =>
      cases c with
      | outer i => cases a <;> rfl
      | inner k =>
        cases a with
        | large i => rfl
        | small a =>
          cases a with
          | outer i => rfl
          | inner l =>
            let z := -(innerOffset j+innerOffset k+innerOffset l)
            have h : (.triple j k l : LiveLayerBox).active p ↔ -2 ≤ z := by
              change p.Q-2 ≤ p.Q-((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) ↔ -2 ≤ z
              have he : (z : ℝ) = -((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) := Int.cast_neg _
              rw [sub_eq_add_neg p.Q ((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ), ← he]
              constructor <;> intro hh
              · have h' : (-2 : ℝ) ≤ (z : ℝ) := by linarith only [hh]
                exact_mod_cast h'
              · have h' : (-2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hh
                linarith only [h']
            change (keep p (.triple j k l)).map ofBox = (if -2 ≤ z then some (.triple z) else none)
            by_cases hz : -2 ≤ z
            · rw [if_pos hz,keep,if_pos (h.mpr hz)]; rfl
            · rw [if_neg hz,keep,if_neg (fun hh => hz (h.mp hh))]; rfl

end TierKey
end BFAsymptotic
