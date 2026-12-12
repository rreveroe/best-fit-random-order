import BFAsymptotic.LayerStep

namespace BFAsymptotic
open LiveLayerBox

inductive CoarseLetter where
  | inner (j : Fin 4)
  | outerSmall
  | outerLarge
  deriving DecidableEq

inductive CoarseAtom where
  | triple (residualOffset : ℤ)
  | mixed
  | outerPair
  | innerPair (j k : ℤ)
  | single (a : CoarseLetter)
  deriving DecidableEq

def letterClass : LayerLetter → CoarseLetter
  | .small (.inner j) => .inner j
  | .small (.outer _) => .outerSmall
  | .large _ => .outerLarge

def atomClass : LiveLayerBox → CoarseAtom
  | .single a => .single (letterClass a)
  | .pair (.inner j) (.inner k) => .innerPair (min (innerOffset j) (innerOffset k)) (max (innerOffset j) (innerOffset k))
  | .pair _ _ => .outerPair
  | .mixed .. => .mixed
  | .triple j k l => .triple (-(innerOffset j+innerOffset k+innerOffset l))

def CoarseAtom.phase : CoarseAtom → Nat
  | .triple _ => 0
  | .mixed => 1
  | .outerPair | .innerPair .. => 2
  | .single _ => 3

@[simp] lemma atom_phase (b : LiveLayerBox) : (atomClass b).phase = b.phase := by
  cases b with
  | pair a b => cases a <;> cases b <;> rfl
  | _ => rfl

/-- Fits in every concrete refinement of an abstract atom. -/
def alwaysFits : CoarseLetter → CoarseAtom → Prop
  | .inner j, .triple v => innerOffset j ≤ v
  | .inner _, .mixed => True
  | _, .triple _ => False
  | _, .mixed => False
  | .outerLarge, .outerPair => False
  | _, _ => True

/-- The guards retained by the envelope. Outer fits on mixed and pair
classes are intentionally nondeterministic when the layer was erased. -/
def mayFit : CoarseLetter → CoarseAtom → Prop
  | .inner j, .triple v => innerOffset j ≤ v
  | _, .triple _ => False
  | .outerLarge, .mixed => False
  | _, _ => True

instance (a : CoarseLetter) (b : CoarseAtom) : Decidable (alwaysFits a b) := by
  cases a <;> cases b <;> simp only [alwaysFits] <;> infer_instance

instance (a : CoarseLetter) (b : CoarseAtom) : Decidable (mayFit a b) := by
  cases a <;> cases b <;> simp only [mayFit] <;> infer_instance

theorem always_fit_sound (p : LayerScale) (a : LayerLetter) (b : LiveLayerBox) (h : b.active p)
    (hf : alwaysFits (letterClass a) (atomClass b)) : p.size a ≤ b.free p := by
  cases b with
  | single c => exact p.any_two_fit c a
  | mixed i c =>
    cases a with
    | large j => exact False.elim hf
    | small z =>
      cases z with
      | inner j => exact p.mixed_accepts_inner i c j h
      | outer j => exact False.elim hf
  | pair c d =>
    cases a with
    | small sm => exact p.pair_accepts_small c d sm
    | large i =>
      cases c with
      | outer j => exact False.elim hf
      | inner j =>
        cases d with
        | outer k => exact False.elim hf
        | inner k => exact p.inner_pair_accepts_large j k i
  | triple j k l =>
    cases a with
    | large i => exact False.elim hf
    | small c =>
      cases c with
      | outer i => exact False.elim hf
      | inner i => exact (p.triple_accepts_inner_iff j k l i).mpr hf

theorem possible_fit_complete (p : LayerScale) (a : LayerLetter) (b : LiveLayerBox)
    (h : p.size a ≤ b.free p) : mayFit (letterClass a) (atomClass b) := by
  cases b with
  | single c => cases a <;> first | exact True.intro | cases ‹SmallType› <;> exact True.intro
  | pair c d => cases a <;> cases c <;> cases d <;> first | exact True.intro | cases ‹SmallType› <;> exact True.intro
  | mixed i c =>
    cases a with
    | small a => cases a <;> exact True.intro
    | large j => exact (not_le_of_gt (p.mixed_rejects_large i j c)) h
  | triple j k l =>
    cases a with
    | large i => exact (not_le_of_gt (p.triple_rejects_large j k l i)) h
    | small c =>
      cases c with
      | outer i => exact (not_le_of_gt (p.triple_rejects_outer j k l i)) h
      | inner i => exact (p.triple_accepts_inner_iff j k l i).mp h

/-- The N offset is the exact residual minus Q; ordering these offsets
uses real residuals and not the age of a different load. -/
theorem triple_class_residual (p : LayerScale) (b : LiveLayerBox) (v : ℤ) (h : atomClass b = .triple v) :
    b.free p = p.Q + v := by
  cases b with
  | triple j k l =>
    simp only [atomClass,CoarseAtom.triple.injEq] at h
    rw [← h]
    simp only [free,LayerScale.tripleFree,Int.cast_neg,sub_eq_add_neg]
  | pair a b => cases a <;> cases b <;> cases h
  | _ => cases h

/-- The local replacement branches of the independently specified coarse
rules. Empty results mean sealing; the mixed/closed fork after an outer
pairing is kept, not assigned a made-up probability. -/
def coarseAfter : CoarseAtom → CoarseLetter → List (Option CoarseAtom)
  | .mixed, _ | .triple _, _ => [none]
  | .outerPair, _ => [none]
  | .innerPair j k, .inner l =>
    let r := -(j+k+innerOffset l)
    if -2 ≤ r then [some (.triple r)] else [none]
  | .innerPair .., _ => [none]
  | .single (.inner j), .inner k => [some (.innerPair (min (innerOffset j) (innerOffset k)) (max (innerOffset j) (innerOffset k)))]
  | .single .outerLarge, .inner _ | .single (.inner _), .outerLarge => [some .mixed]
  | .single .outerLarge, .outerLarge => [none]
  | .single .outerLarge, .outerSmall | .single .outerSmall, .outerLarge => [some .mixed, none]
  | .single _, _ => [some .outerPair]

private lemma triple_active_iff (p : LayerScale) (j k l : Fin 4) :
    (.triple j k l : LiveLayerBox).active p ↔ -2 ≤ -(innerOffset j+innerOffset k+innerOffset l) := by
  change p.Q - 2 ≤ p.Q - ((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) ↔ _
  constructor
  · intro h
    have he : (-2:ℝ) ≤ -((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) := by linarith
    exact_mod_cast he
  · intro h
    have he : (-2:ℝ) ≤ -((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) := by exact_mod_cast h
    linarith

/-- Every exact single-box update occurs among the coarse allowed choices. -/
theorem coarse_after_complete (p : LayerScale) (b : LiveLayerBox) (a : LayerLetter) :
    (after p b a).map atomClass ∈ coarseAfter (atomClass b) (letterClass a) := by
  classical
  cases b with
  | mixed _ _ => cases a <;> simp [atomClass,coarseAfter,after]
  | triple _ _ _ => cases a <;> simp [atomClass,coarseAfter,after]
  | pair b c =>
    cases b <;> cases c <;> cases a
    all_goals try solve | simp [atomClass,letterClass,coarseAfter,after]
    all_goals rename_i sm; cases sm
    all_goals try solve | simp [atomClass,letterClass,coarseAfter,after]
    rename_i j k l
    have he : min (innerOffset j) (innerOffset k) + max (innerOffset j) (innerOffset k) = innerOffset j + innerOffset k := by
      rcases le_total (innerOffset j) (innerOffset k) with h | h
      · rw [min_eq_left h,max_eq_right h]
      · rw [min_eq_right h,max_eq_left h,add_comm]
    simp only [after,keep,atomClass,letterClass,coarseAfter,he]
    by_cases h : (.triple j k l : LiveLayerBox).active p
    · rw [if_pos h, if_pos ((triple_active_iff p j k l).mp h)]
      simp [atomClass]
    · rw [if_neg h, if_neg (fun hh => h ((triple_active_iff p j k l).mpr hh))]
      simp
  | single b =>
    have hi (i : Fin 256) (j : Fin 4) : keep p (.mixed i (.inner j)) = some (.mixed i (.inner j)) :=
      if_pos (p.mixed_inner_active i j)
    cases b with
    | large i =>
      cases a with
      | large j => simp [atomClass, letterClass, coarseAfter, after]
      | small s =>
        cases s with
        | inner j => simp [atomClass, letterClass, coarseAfter, after, hi i j]
        | outer j =>
          simp only [atomClass, letterClass, coarseAfter, after, keep]
          split <;> simp [atomClass]
    | small s =>
      cases a with
      | small t => cases s <;> cases t <;> simp [atomClass, letterClass, coarseAfter, after]
      | large i =>
        cases s with
        | inner j => simp [atomClass, letterClass, coarseAfter, after, hi i j]
        | outer j =>
          simp only [atomClass, letterClass, coarseAfter, after, keep]
          split <;> simp [atomClass]

end BFAsymptotic
