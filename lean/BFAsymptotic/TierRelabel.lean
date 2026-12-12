import BFAsymptotic.TierStep

namespace BFAsymptotic
namespace TierKey

abbrev Tier := Fin 256

/-- Relabel only the tiers present in the word; no monotonicity is assumed
at tiers outside that word. -/
structure Renaming where
  support : Set Tier
  apply : Tier → Tier
  strict : StrictMonoOn apply support

namespace Renaming
variable (R : Renaming)

def small : SmallType → SmallType
  | .inner j => .inner j
  | .outer i => .outer (R.apply i)

def letter : LayerLetter → LayerLetter
  | .small a => .small (R.small a)
  | .large i => .large (R.apply i)

def key : TierKey → TierKey
  | .single a => .single (R.letter a)
  | .mixed i => .mixed (R.apply i)
  | .outerPair i => .outerPair (R.apply i)
  | .triple z => .triple z
  | .innerPair j k => .innerPair j k

def smallOn : SmallType → Prop
  | .inner _ => True
  | .outer i => i ∈ R.support

def letterOn : LayerLetter → Prop
  | .small a => R.smallOn a
  | .large i => i ∈ R.support

def keyOn : TierKey → Prop
  | .single a => R.letterOn a
  | .mixed i | .outerPair i => i ∈ R.support
  | _ => True

private lemma lt_iff {i j : Tier} (hi : i ∈ R.support) (hj : j ∈ R.support) :
    R.apply i < R.apply j ↔ i < j := R.strict.lt_iff_lt hi hj

private lemma le_iff {i j : Tier} (hi : i ∈ R.support) (hj : j ∈ R.support) :
    R.apply i ≤ R.apply j ↔ i ≤ j := R.strict.le_iff_le hi hj

private lemma max_map {i j : Tier} (hi : i ∈ R.support) (hj : j ∈ R.support) :
    R.apply (max i j) = max (R.apply i) (R.apply j) := by
  rcases le_total i j with h | h
  · rw [max_eq_right h,max_eq_right ((R.le_iff hi hj).mpr h)]
  · rw [max_eq_left h,max_eq_left ((R.le_iff hj hi).mpr h)]

@[simp] theorem letter_coarse (a : LayerLetter) : letterClass (R.letter a) = letterClass a := by
  cases a with
  | small a => cases a <;> rfl
  | large _ => rfl

@[simp] theorem key_coarse (b : TierKey) : (R.key b).coarse = b.coarse := by
  cases b <;> simp [key,coarse]

@[simp] theorem key_phase (b : TierKey) : (R.key b).phase = b.phase := by simp [phase]

theorem fits_map {a : LayerLetter} {b : TierKey} (ha : R.letterOn a) (hb : R.keyOn b) :
    fits (R.letter a) (R.key b) ↔ fits a b := by
  cases b <;> cases a with
  | large i => first | rfl | exact R.le_iff hb ha
  | small a => cases a <;> first | rfl | exact R.le_iff ha hb

theorem precedes_map {b c : TierKey} (hb : R.keyOn b) (hc : R.keyOn c) :
    precedes (R.key b) (R.key c) ↔ precedes b c := by
  unfold precedes
  rw [key_phase,key_phase]
  cases b <;> cases c <;> try rfl
  exact or_congr Iff.rfl (R.lt_iff hb hc)

private lemma map_mixedKey {i : Tier} {a : SmallType} (hi : i ∈ R.support) (ha : R.smallOn a) :
    (mixedKey i a).map R.key = mixedKey (R.apply i) (R.small a) := by
  cases a with
  | inner _ => rfl
  | outer j =>
    have hh : R.apply j ≤ R.apply i ↔ j ≤ i := R.le_iff ha hi
    by_cases h : j ≤ i
    · simp [mixedKey,small,if_pos h,if_pos (hh.mpr h),key]
    · simp [mixedKey,small,if_neg h,if_neg (fun h' => h (hh.mp h'))]

private lemma map_pairKey (a b : SmallType) (ha : R.smallOn a) (hb : R.smallOn b) :
    R.key (pairKey a b) = pairKey (R.small a) (R.small b) := by
  cases a <;> cases b <;> try rfl
  exact congrArg TierKey.outerPair (R.max_map ha hb)

theorem after_map {a : LayerLetter} {b : TierKey} (ha : R.letterOn a) (hb : R.keyOn b) :
    (after b a).map R.key = after (R.key b) (R.letter a) := by
  cases b with
  | single b =>
    cases b <;> cases a with
    | large _ => first | rfl | exact R.map_mixedKey ha hb
    | small a => first | exact R.map_mixedKey hb ha | exact congrArg some (R.map_pairKey _ _ hb ha)
  | innerPair j k =>
    cases a with
    | large _ => rfl
    | small a =>
      cases a with
      | outer _ => rfl
      | inner t => simp only [key,letter,small,after]; split <;> rfl
  | _ => cases a <;> rfl

private lemma replacement_on {a : LayerLetter} {b c : TierKey} (ha : R.letterOn a) (hb : R.keyOn b)
    (hc : c ∈ (after b a).toList) : R.keyOn c := by
  have hm (i : Tier) (x : SmallType) (hi : i ∈ R.support) (hc : c ∈ (mixedKey i x).toList) : R.keyOn c := by
    cases x with
    | inner j =>
      have he : c = .mixed i := List.mem_singleton.mp hc
      subst c; exact hi
    | outer j =>
      change c ∈ (if j ≤ i then some (.mixed i) else none).toList at hc
      split at hc
      · have he : c = .mixed i := List.mem_singleton.mp hc
        subst c; exact hi
      · exact False.elim (List.not_mem_nil hc)
  cases b with
  | single b =>
    cases b with
    | large i => cases a with | large j => simp [after] at hc | small x => exact hm i x hb hc
    | small x =>
      cases a with
      | large j => exact hm j x ha hc
      | small y =>
        have he : c = pairKey x y := by simpa [after] using hc
        subst c
        cases x <;> cases y <;> try first | exact ha | exact hb | trivial
        next i j =>
          change max i j ∈ R.support
          rcases le_total i j with h | h
          · rw [max_eq_right h]; exact ha
          · rw [max_eq_left h]; exact hb
  | innerPair j k =>
    cases a with
    | large _ => simp [after] at hc
    | small a =>
      cases a with
      | outer _ => simp [after] at hc
      | inner l =>
        simp only [after] at hc
        split at hc
        · have he : c = .triple (-(innerOffset j+innerOffset k+innerOffset l)) := by simpa using hc
          subst c; trivial
        · simp at hc
  | _ => simp [after] at hc

/-- Derive supportedness of every live key after a real effective step. -/
theorem move_support {a : LayerLetter} {s t : Bag} {o : ℕ} (h : Move a s t o)
    (ha : R.letterOn a) (hs : ∀ b ∈ s, R.keyOn b) : ∀ b ∈ t, R.keyOn b := by
  cases h with
  | openBin _ =>
    intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | h
    · exact ha
    · exact hs b h
  | place b hb hf hp =>
    intro c hc
    rcases Multiset.mem_add.mp hc with hc | hc
    · exact hs c (Multiset.mem_of_mem_erase hc)
    · exact R.replacement_on ha (hs b hb) hc

/-- The effective greedy step commutes with relabeling all tiers actually
used. Removing one fixed occurrence commutes with relabeling even at a tie. -/
theorem map_move {a : LayerLetter} {s t : Bag} {o : ℕ} (h : Move a s t o)
    (ha : R.letterOn a) (hs : ∀ b ∈ s, R.keyOn b) :
    Move (R.letter a) (s.map R.key) (t.map R.key) o := by
  cases h with
  | openBin h =>
    rw [Multiset.map_cons]
    apply Move.openBin
    intro b hb hf
    obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hb
    exact h c hc ((R.fits_map ha (hs _ hc)).mp hf)
  | place b hb hf hp =>
    rw [Multiset.map_add,Multiset.map_erase_of_mem R.key s hb]
    have he : Multiset.map R.key ((after b a).toList : Bag) = ((after (R.key b) (R.letter a)).toList : Bag) := by
      rw [← R.after_map ha (hs b hb)]
      cases after b a <;> rfl
    rw [he]
    refine Move.place _ _ (Multiset.mem_map_of_mem _ hb) ((R.fits_map ha (hs b hb)).mpr hf) ?_
    intro c hc hfit hpr
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hc
    exact hp d hd ((R.fits_map ha (hs _ hd)).mp hfit) ((R.precedes_map (hs _ hd) (hs _ hb)).mp hpr)

end Renaming
end TierKey
end BFAsymptotic
