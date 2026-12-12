import BFAsymptotic.Replica
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BFAsymptotic

/-- Carry the exact integer-scale residuals as reals, so normalization by
`4Q` is order preserving. `LayerScale` is proved for the replica below. -/
structure LayerScale where
  Q : ℝ
  X : ℝ
  offset : Fin 256 → ℝ
  largeMax : 32 ≤ X
  room : 5*X+5 ≤ Q
  tierBounds : ∀ i, 32 ≤ offset i ∧ offset i ≤ X
  tierGap : ∀ i j, i < j → 3*offset i ≤ offset j

noncomputable def replicaScale : LayerScale where
  Q := replicaQ
  X := tierOffset 255
  offset i := tierOffset i.val
  largeMax := by
    unfold tierOffset
    have h : (1 : ℝ) ≤ (3 : ℝ)^255 := one_le_pow₀ (by norm_num)
    linarith
  room := le_rfl
  tierBounds i := by
    unfold tierOffset
    constructor
    · have h : (1 : ℝ) ≤ (3 : ℝ)^i.val := one_le_pow₀ (by norm_num)
      linarith
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)
  tierGap i j hij := by
    unfold tierOffset
    have hh : i.val+1 ≤ j.val := Nat.succ_le_of_lt hij
    have pp := pow_le_pow_right₀ (show (1 : ℝ) ≤ (3 : ℝ) by norm_num) hh
    rw [pow_succ] at pp
    linarith only [pp]

/-- Four physical inner labels, with their exact offsets from Q. -/
def innerOffset : Fin 4 → ℤ := ![-2,-1,3,6]

inductive SmallType where
  | inner (j : Fin 4)
  | outer (i : Fin 256)
  deriving DecidableEq

inductive LayerLetter where
  | small (a : SmallType)
  | large (i : Fin 256)
  deriving DecidableEq

namespace LayerScale
noncomputable section
variable (p : LayerScale)

def minSize : ℝ := p.Q-2

def smallOffset : SmallType → ℝ
  | .inner j => innerOffset j
  | .outer i => p.offset i

def size : LayerLetter → ℝ
  | .small a => p.Q+p.smallOffset a
  | .large i => 2*p.Q-2*p.offset i

def singleFree (a : LayerLetter) : ℝ := 4*p.Q-p.size a

def pairFree (a b : SmallType) : ℝ := 2*p.Q-p.smallOffset a-p.smallOffset b

def mixedFree (i : Fin 256) (a : SmallType) : ℝ := p.Q+2*p.offset i-p.smallOffset a

def tripleFree (j k l : Fin 4) : ℝ := p.Q-(innerOffset j+innerOffset k+innerOffset l : ℤ)

private lemma inner_bounds (j : Fin 4) : (-2:ℝ) ≤ innerOffset j ∧ (innerOffset j:ℝ) ≤ 6 := by
  have h : (j.val : ℕ) = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by have hj := j.isLt; omega
  rcases h with h | h | h | h
  · have he : j = (0 : Fin 4) := Fin.ext h
    subst j; norm_num [innerOffset]
  · have he : j = (1 : Fin 4) := Fin.ext h
    subst j; norm_num [innerOffset]
  · have he : j = (2 : Fin 4) := Fin.ext h
    subst j; have h' : innerOffset (2 : Fin 4) = 3 := by decide
    rw [h']; norm_num
  · have he : j = (3 : Fin 4) := Fin.ext h
    subst j; have h' : innerOffset (3 : Fin 4) = 6 := by decide
    rw [h']; norm_num

lemma small_bounds (a : SmallType) : -2 ≤ p.smallOffset a ∧ p.smallOffset a ≤ p.X := by
  cases a with
  | inner j => have hh := inner_bounds j; simp only [smallOffset]; constructor <;> linarith [p.largeMax]
  | outer i => have hh := p.tierBounds i; simp only [smallOffset]; constructor <;> linarith

lemma size_bounds (a : LayerLetter) : p.minSize ≤ p.size a ∧ p.size a ≤ 2*p.Q-64 := by
  cases a with
  | small x =>
    have h := p.small_bounds x
    simp only [size,minSize]
    constructor <;> linarith [p.room,p.largeMax]
  | large i =>
    have h := p.tierBounds i
    simp only [size,minSize]
    constructor <;> linarith [p.room,p.largeMax]

/-- Every two arrivals fit together; every newly opened singleton is active. -/
theorem any_two_fit (a b : LayerLetter) : p.size b ≤ p.singleFree a := by
  have ha := (p.size_bounds a).2
  have hb := (p.size_bounds b).2
  unfold singleFree
  linarith

lemma pair_bounds (a b : SmallType) : 2*p.Q-2*p.X ≤ p.pairFree a b ∧ p.pairFree a b ≤ 2*p.Q+4 := by
  have ha := p.small_bounds a
  have hb := p.small_bounds b
  unfold pairFree
  constructor <;> linarith

theorem pair_accepts_small (a b c : SmallType) : p.size (.small c) ≤ p.pairFree a b := by
  have hc := (p.small_bounds c).2
  have hab := (p.pair_bounds a b).1
  simp only [size]
  linarith [p.room,p.largeMax]

theorem pair_beats_single (a b : SmallType) (c : LayerLetter) : p.pairFree a b < p.singleFree c := by
  have hc := (p.size_bounds c).2
  have hab := (p.pair_bounds a b).2
  unfold singleFree
  linarith

/-- The residual of a mixed pair survives exactly when the outer small is
no higher than the large tier; an inner small always survives. -/
theorem mixed_inner_active (i : Fin 256) (j : Fin 4) : p.minSize ≤ p.mixedFree i (.inner j) := by
  have hi := p.tierBounds i
  have hj := inner_bounds j
  simp only [mixedFree,minSize,smallOffset]
  linarith

theorem mixed_outer_active_iff (i j : Fin 256) : p.minSize ≤ p.mixedFree i (.outer j) ↔ j ≤ i := by
  have hi := p.tierBounds i
  simp only [mixedFree,minSize,smallOffset]
  constructor
  · intro h
    by_contra! hij
    linarith only [p.tierGap i j hij,hi.1,h]
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · have hj := (p.tierBounds j).1
      linarith only [p.tierGap j i h,hj]
    · linarith

lemma mixed_bounds (i : Fin 256) (a : SmallType) (ha : p.minSize ≤ p.mixedFree i a) :
    p.Q+p.offset i ≤ p.mixedFree i a ∧ p.mixedFree i a ≤ p.Q+2*p.offset i+2 := by
  have hi := p.tierBounds i
  have hb := p.small_bounds a
  refine ⟨?_,by unfold mixedFree; linarith⟩
  cases a with
  | inner j => have hc := inner_bounds j; simp only [mixedFree,smallOffset]; linarith
  | outer j =>
    have h := (p.mixed_outer_active_iff i j).mp ha
    simp only [mixedFree,smallOffset]
    rcases lt_or_eq_of_le h with hh | rfl
    · have hj := (p.tierBounds j).1
      linarith only [p.tierGap j i hh,hj]
    · linarith

/-- The survivor can accept every inner and only the permitted outer-small
layers; these relations concern the actual residual, not just a label. -/
theorem mixed_accepts_inner (i : Fin 256) (a : SmallType) (j : Fin 4)
    (ha : p.minSize ≤ p.mixedFree i a) : p.size (.small (.inner j)) ≤ p.mixedFree i a := by
  have h := (p.mixed_bounds i a ha).1
  have hj := (inner_bounds j).2
  simp only [size,smallOffset]
  linarith [p.tierBounds i]

theorem mixed_accepts_outer_iff (i : Fin 256) (a : SmallType) (j : Fin 256)
    (ha : p.minSize ≤ p.mixedFree i a) : p.size (.small (.outer j)) ≤ p.mixedFree i a ↔ j ≤ i := by
  obtain ⟨hL,hU⟩ := p.mixed_bounds i a ha
  obtain ⟨hmin,_⟩ := p.tierBounds i
  simp only [size,smallOffset]
  constructor
  · intro h
    by_contra! hij
    linarith only [p.tierGap i j hij,hmin,h,hU]
  · intro h
    rcases lt_or_eq_of_le h with hj | rfl
    · have hmin := (p.tierBounds j).1
      linarith only [p.tierGap j i hj,hmin,hL]
    · exact hL

/-- Residual-priority statements, with strict inequalities excluding a tie
between different coarse classes. -/
theorem mixed_beats_pair (i : Fin 256) (a b c : SmallType) : p.mixedFree i a < p.pairFree b c := by
  have ha := (p.small_bounds a).1
  have hb := (p.pair_bounds b c).1
  have hi := (p.tierBounds i).2
  unfold mixedFree
  linarith [p.room,p.largeMax]

theorem triple_beats_mixed (j k l : Fin 4) (i : Fin 256) (a : SmallType)
    (ha : p.minSize ≤ p.mixedFree i a) : p.tripleFree j k l < p.mixedFree i a := by
  have hb := (p.mixed_bounds i a ha).1
  have hi := (p.tierBounds i).1
  have hj := (inner_bounds j).1
  have hk := (inner_bounds k).1
  have hl := (inner_bounds l).1
  simp only [tripleFree, Int.cast_add]
  linarith

theorem triple_beats_pair (j k l : Fin 4) (a b : SmallType) : p.tripleFree j k l < p.pairFree a b := by
  have hb := (p.pair_bounds a b).1
  have hj := (inner_bounds j).1
  have hk := (inner_bounds k).1
  have hl := (inner_bounds l).1
  simp only [tripleFree, Int.cast_add]
  linarith [p.room,p.largeMax]

/-- Any actual placement into a mixed pair or an all-inner triple seals
that selected bin. This is used to justify the opening-reward bookkeeping. -/
theorem mixed_then_closed (i : Fin 256) (a : SmallType) (b : LayerLetter) :
    p.mixedFree i a - p.size b < p.minSize := by
  have ha := (p.small_bounds a).1
  have hb := (p.size_bounds b).1
  have hi := (p.tierBounds i).2
  unfold mixedFree minSize at *
  linarith [p.room,p.largeMax]

theorem triple_then_closed (j k l : Fin 4) (a : LayerLetter) : p.tripleFree j k l-p.size a < p.minSize := by
  have ht := (p.size_bounds a).1
  have hj := (inner_bounds j).1
  have hk := (inner_bounds k).1
  have hl := (inner_bounds l).1
  simp only [tripleFree,Int.cast_add,minSize] at *
  linarith [p.room,p.largeMax]

/-- An N box can only receive an inner item. For an inner item, its
actual offset is compared with the actual residual offset. -/
theorem triple_accepts_inner_iff (j k l t : Fin 4) :
    p.size (.small (.inner t)) ≤ p.tripleFree j k l ↔ innerOffset t ≤ -(innerOffset j+innerOffset k+innerOffset l) := by
  simp only [size,smallOffset,tripleFree]
  rw [le_sub_iff_add_le, add_comm (p.Q + (innerOffset t:ℝ)), ← add_assoc]
  constructor
  · intro h
    have h' : (innerOffset t : ℝ) ≤ -((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (innerOffset t : ℝ) ≤ -((innerOffset j+innerOffset k+innerOffset l : ℤ) : ℝ) := by exact_mod_cast h
    linarith

theorem triple_rejects_outer (j k l : Fin 4) (i : Fin 256) :
    p.tripleFree j k l < p.size (.small (.outer i)) := by
  have hj := (inner_bounds j).1
  have hk := (inner_bounds k).1
  have hl := (inner_bounds l).1
  have hi := (p.tierBounds i).1
  simp only [size,smallOffset,tripleFree,Int.cast_add]
  linarith

theorem triple_rejects_large (j k l : Fin 4) (i : Fin 256) : p.tripleFree j k l < p.size (.large i) := by
  have hj := (inner_bounds j).1
  have hk := (inner_bounds k).1
  have hl := (inner_bounds l).1
  have hi := (p.tierBounds i).2
  simp only [size,tripleFree,Int.cast_add]
  linarith [p.room,p.largeMax]

theorem mixed_rejects_large (i j : Fin 256) (a : SmallType) : p.mixedFree i a < p.size (.large j) := by
  have hi := (p.tierBounds i).2
  have hj := (p.tierBounds j).2
  have ha := (p.small_bounds a).1
  simp only [size,mixedFree]
  linarith [p.room,p.largeMax]

theorem mixed_strict_tier_priority (i j : Fin 256) (a b : SmallType)
    (hij : i < j) (hb : p.minSize ≤ p.mixedFree j b) : p.mixedFree i a < p.mixedFree j b := by
  have hu : p.mixedFree i a ≤ p.Q+2*p.offset i+2 := by
    unfold mixedFree
    linarith [(p.small_bounds a).1]
  have hl := (p.mixed_bounds j b hb).1
  linarith only [hu,hl,p.tierGap i j hij,(p.tierBounds i).1]

/-- A pair with two inner items is always compatible with a large item.
A pair whose higher small tier is i is compatible precisely with large
items of tier at least i. -/
theorem inner_pair_accepts_large (j k : Fin 4) (i : Fin 256) :
    p.size (.large i) ≤ p.pairFree (.inner j) (.inner k) := by
  have hj := (inner_bounds j).2
  have hk := (inner_bounds k).2
  have hi := (p.tierBounds i).1
  simp only [size,pairFree,smallOffset]
  linarith

theorem outer_pair_accepts_large_iff (i j : Fin 256) (b : SmallType) (hb : p.smallOffset b ≤ p.offset i) :
    p.size (.large j) ≤ p.pairFree (.outer i) b ↔ i ≤ j := by
  have hb₀ := (p.small_bounds b).1
  have hj := (p.tierBounds j).1
  change 2*p.Q-2*p.offset j ≤ 2*p.Q-p.offset i-p.smallOffset b ↔ i ≤ j
  constructor
  · intro h
    by_contra! hj'
    linarith only [p.tierGap j i hj', h, hb₀, hj]
  · intro h
    have hh : p.offset i ≤ p.offset j := by
      rcases lt_or_eq_of_le h with h | rfl
      · linarith only [p.tierGap i j h,(p.tierBounds i).1]
      · rfl
    linarith only [hh,hb]

theorem two_large_closed (i j : Fin 256) : p.singleFree (.large i)-p.size (.large j) < p.minSize := by
  simp only [singleFree,size,minSize]
  linarith [p.room,p.largeMax,(p.tierBounds i).2,(p.tierBounds j).2]

theorem any_pair_large_closed (a b : SmallType) (i : Fin 256) : p.pairFree a b-p.size (.large i) < p.minSize := by
  simp only [pairFree,size,minSize]
  linarith [p.room,p.largeMax,(p.small_bounds a).1,(p.small_bounds b).1,(p.tierBounds i).2]

theorem any_outer_triple_closed (i : Fin 256) (a b : SmallType) :
    p.Q-p.offset i-p.smallOffset a-p.smallOffset b < p.minSize := by
  unfold minSize
  linarith [(p.small_bounds a).1,(p.small_bounds b).1,(p.tierBounds i).1]

end
end LayerScale
end BFAsymptotic
