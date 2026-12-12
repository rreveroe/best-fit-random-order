import BFAsymptotic.LayerGeometry
import BFAsymptotic.ActiveProjection
import Mathlib.Tactic.Ring

namespace BFAsymptotic
open BFShared

/-- Actual types stored in each possible live box. Unlike the coarse
counter table this retains the large tier in a mixed box and both small
types of every pair. -/
inductive LiveLayerBox where
  | single (a : LayerLetter)
  | pair (a b : SmallType)
  | mixed (i : Fin 256) (a : SmallType)
  | triple (j k l : Fin 4)
  deriving DecidableEq

namespace LiveLayerBox
noncomputable section
variable (p : LayerScale)

def free : LiveLayerBox → ℝ
  | .single a => p.singleFree a
  | .pair a b => p.pairFree a b
  | .mixed i a => p.mixedFree i a
  | .triple j k l => p.tripleFree j k l

/-- Lower number means higher BF priority when both boxes are eligible. -/
def phase : LiveLayerBox → Nat
  | .triple .. => 0
  | .mixed .. => 1
  | .pair .. => 2
  | .single .. => 3

def cap : ℝ := 4*p.Q

def active (b : LiveLayerBox) : Prop := p.minSize ≤ b.free p

def itemSize (a : LayerLetter) : ℝ := p.size a / cap p

def minItem : ℝ := p.minSize / cap p

def load (b : LiveLayerBox) : ℝ := 1-b.free p/cap p

lemma cap_pos : 0 < cap p := by
  unfold cap
  linarith [p.room,p.largeMax]

lemma fit_iff (b : LiveLayerBox) (a : LayerLetter) : b.load p + itemSize p a ≤ 1 ↔ p.size a ≤ b.free p := by
  unfold load itemSize
  rw [sub_add_eq_add_sub, add_sub_assoc, add_le_iff_nonpos_right, sub_nonpos,
    div_le_div_iff_of_pos_right (cap_pos p)]

lemma active_iff_load (b : LiveLayerBox) : b.active p ↔ b.load p + minItem p ≤ 1 := by
  unfold active load minItem
  rw [sub_add_eq_add_sub, add_sub_assoc, add_le_iff_nonpos_right, sub_nonpos,
    div_le_div_iff_of_pos_right (cap_pos p)]

lemma min_le_item (a : LayerLetter) : minItem p ≤ itemSize p a := by
  exact div_le_div_of_nonneg_right (p.size_bounds a).1 (cap_pos p).le

lemma single_active (a : LayerLetter) : (.single a : LiveLayerBox).active p :=
  ((p.size_bounds a).1).trans (p.any_two_fit a a)

lemma single_load (a : LayerLetter) : (.single a : LiveLayerBox).load p = itemSize p a := by
  change 1 - (cap p - p.size a)/cap p = p.size a/cap p
  rw [sub_div, div_self (cap_pos p).ne']
  ring

/-- Strict geometric order across live shapes: if an eligible higher
priority class is present, a lower class cannot win. -/
theorem phase_strict_free (b c : LiveLayerBox) (hb : b.active p) (hc : c.active p)
    (h : b.phase < c.phase) : b.free p < c.free p := by
  cases b <;> cases c <;> simp only [phase, free] at h ⊢ <;> try omega
  case pair.single a b c => exact p.pair_beats_single a b c
  case mixed.single i a c => exact (p.mixed_beats_pair i a a a).trans (p.pair_beats_single a a c)
  case mixed.pair i a b c => exact p.mixed_beats_pair i a b c
  case triple.single j k l a =>
    let b := SmallType.inner j
    exact (p.triple_beats_pair j k l b b).trans (p.pair_beats_single b b a)
  case triple.pair j k l a b => exact p.triple_beats_pair j k l a b
  case triple.mixed j k l i a => exact p.triple_beats_mixed j k l i a hc

lemma load_strict_of_free (b c : LiveLayerBox) (h : b.free p < c.free p) : c.load p < b.load p := by
  unfold load
  exact sub_lt_sub_left (div_lt_div_of_pos_right h (cap_pos p)) 1

def keep (r : LiveLayerBox) : Option LiveLayerBox :=
  @ite _ (r.active p) (Classical.propDecidable _) (some r) none

/-- If the selected box is live and compatible, this is its exact live
replacement (or disappearance). No preference is decided by this function. -/
def after : LiveLayerBox → LayerLetter → Option LiveLayerBox
  | .single (.large i), .small a => keep p (.mixed i a)
  | .single (.small a), .large i => keep p (.mixed i a)
  | .single (.small a), .small b => some (.pair a b)
  | .pair (.inner j) (.inner k), .small (.inner l) => keep p (.triple j k l)
  | _, _ => none

private lemma after_keep_correct (r : LiveLayerBox) (x : ℝ) (h : r.load p = x) :
    (keep p r).toList.map (load p) = activeLoads (minItem p) [x] := by
  classical
  by_cases hr : r.active p
  · have hfit := (active_iff_load p r).mp hr
    rw [← h]
    simp [keep, hr, activeLoads, hfit]
  · have hfit : ¬ r.load p + minItem p ≤ 1 := fun hf => hr ((active_iff_load p r).mpr hf)
    simp [keep, hr, activeLoads, ← h, hfit]

/-- Unscaled residual subtraction identifies the exact normalized load
update. Used both for a surviving box and for proof of sealing. -/
lemma after_load_finishes (b c : LiveLayerBox) (a : LayerLetter)
    (h : c.free p = b.free p-p.size a) : c.load p = b.load p+itemSize p a := by
  simp only [load,itemSize,h,sub_div]
  ring

private theorem closed_after (b : LiveLayerBox) (a : LayerLetter)
    (h : b.free p-p.size a < p.minSize) :
    activeLoads (minItem p) [b.load p+itemSize p a] = [] := by
  have hf : ¬ b.load p+itemSize p a+minItem p ≤ 1 := by
    intro hfit
    unfold load itemSize minItem at hfit
    have h' : p.minSize / cap p ≤ (b.free p-p.size a)/cap p := by
      rw [sub_div]; linarith only [hfit]
    exact (not_le_of_gt h) ((div_le_div_iff_of_pos_right (cap_pos p)).mp h')
  simp [activeLoads,hf]

private lemma pair_active (a b : SmallType) : (.pair a b : LiveLayerBox).active p :=
  ((p.size_bounds (.small a)).1).trans (p.pair_accepts_small a b a)

/-- L3-A-UPDATE: exact one-box residual update for every live shape.
Selection happens separately by the shared BF preference rule. -/
theorem after_represents_update (b : LiveLayerBox) (a : LayerLetter) :
    (after p b a).toList.map (load p) = activeLoads (minItem p) [b.load p+itemSize p a] := by
  cases b with
  | single b =>
    cases b with
    | large i =>
      cases a with
      | large j =>
        have hh := closed_after p (.single (.large i)) (.large j) (p.two_large_closed i j)
        simpa only [after, Option.toList_none, List.map_nil] using hh.symm
      | small a =>
        have he : (.mixed i a : LiveLayerBox).load p = (.single (.large i) : LiveLayerBox).load p+itemSize p (.small a) := by
          apply after_load_finishes; simp only [free, LayerScale.singleFree, LayerScale.size, LayerScale.mixedFree]; ring
        exact after_keep_correct p _ _ he
    | small b =>
      cases a with
      | large i =>
        have he : (.mixed i b : LiveLayerBox).load p = (.single (.small b) : LiveLayerBox).load p+itemSize p (.large i) := by
          apply after_load_finishes; simp only [free, LayerScale.singleFree, LayerScale.size, LayerScale.mixedFree]; ring
        exact after_keep_correct p _ _ he
      | small a =>
        have he : (.pair b a : LiveLayerBox).load p = (.single (.small b) : LiveLayerBox).load p+itemSize p (.small a) := by
          apply after_load_finishes; simp only [free, LayerScale.singleFree, LayerScale.size, LayerScale.pairFree]; ring
        have hf := (active_iff_load p (.pair b a)).mp (pair_active p b a)
        rw [← he]
        simp [after,activeLoads,hf]
  | mixed i b =>
    have hh := closed_after p (.mixed i b) a (p.mixed_then_closed i b a)
    simpa only [after, Option.toList_none, List.map_nil] using hh.symm
  | triple j k l =>
    have hh := closed_after p (.triple j k l) a (p.triple_then_closed j k l a)
    simpa only [after, Option.toList_none, List.map_nil] using hh.symm
  | pair b c =>
    cases a with
    | large i =>
      have hh := closed_after p (.pair b c) (.large i) (p.any_pair_large_closed b c i)
      cases b <;> cases c <;> simpa only [after, Option.toList_none, List.map_nil] using hh.symm
    | small a =>
      cases b with
      | outer i =>
        have h : (.pair (.outer i) c : LiveLayerBox).free p-p.size (.small a) < p.minSize := by
          have hh := p.any_outer_triple_closed i c a
          simp only [free, LayerScale.size, LayerScale.pairFree, LayerScale.smallOffset] at hh ⊢
          linarith only [hh]
        have hh := closed_after p (.pair (.outer i) c) (.small a) h
        simpa only [after, Option.toList_none, List.map_nil] using hh.symm
      | inner j =>
        cases c with
        | outer i =>
          have h : (.pair (.inner j) (.outer i) : LiveLayerBox).free p-p.size (.small a) < p.minSize := by
            have hh := p.any_outer_triple_closed i (.inner j) a
            simp only [free, LayerScale.size, LayerScale.pairFree, LayerScale.smallOffset] at hh ⊢
            linarith only [hh]
          have hh := closed_after p (.pair (.inner j) (.outer i)) (.small a) h
          simpa only [after, Option.toList_none, List.map_nil] using hh.symm
        | inner k =>
          cases a with
          | outer i =>
            have h : (.pair (.inner j) (.inner k) : LiveLayerBox).free p-p.size (.small (.outer i)) < p.minSize := by
              have hh := p.any_outer_triple_closed i (.inner j) (.inner k)
              simp only [free, LayerScale.size, LayerScale.pairFree, LayerScale.smallOffset] at hh ⊢
              linarith only [hh]
            have hh := closed_after p (.pair (.inner j) (.inner k)) (.small (.outer i)) h
            simpa only [after, Option.toList_none, List.map_nil] using hh.symm
          | inner l =>
            have hh : (.triple j k l : LiveLayerBox).load p = (.pair (.inner j) (.inner k) : LiveLayerBox).load p+itemSize p (.small (.inner l)) := by
              apply after_load_finishes
              simp only [free, LayerScale.size, LayerScale.pairFree, LayerScale.tripleFree, LayerScale.smallOffset, Int.cast_add]
              ring
            exact after_keep_correct p _ _ hh

end
end LiveLayerBox
end BFAsymptotic
