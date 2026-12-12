import BFAsymptotic.TierRelabel

namespace BFAsymptotic
open LiveLayerBox
namespace TierKey

/-- Metadata for the shared run, not another packing algorithm. This is
uniform across scales satisfying the layer separation inequalities. -/
structure Lifted (p : LayerScale) where
  full : BFShared.State
  live : List LiveLayerBox
  projection : activeLoads (minItem p) full = live.map (load p)
  active : ∀ b ∈ live, b.active p
  sparse : TierKey.sparse live

namespace Lifted
variable {p q : LayerScale}

def empty (p : LayerScale) : Lifted p := ⟨[],[],rfl,by simp,by simp [TierKey.sparse]⟩

private theorem step_exists (s : Lifted p) (a : LayerLetter) :
    ∃ y, LayerStep p a s.live y (opensAt s.full (itemSize p a)) ∧
      activeLoads (minItem p) (BFShared.step s.full (itemSize p a)) = y.map (load p) ∧
      ∀ b ∈ y, b.active p :=
  represented_shared_step p s.full s.live a s.projection s.active

noncomputable def next (s : Lifted p) (a : LayerLetter) : Lifted p :=
  let ex := step_exists s a
  ⟨BFShared.step s.full (itemSize p a), Classical.choose ex,
    (Classical.choose_spec ex).2.1, (Classical.choose_spec ex).2.2,
    sparse_step p a (Classical.choose_spec ex).1 s.sparse s.active⟩

theorem move (s : Lifted p) (a : LayerLetter) :
    Move a (stock s.live) (stock (s.next a).live) (opensAt s.full (itemSize p a)) :=
  refines p a (Classical.choose_spec (step_exists s a)).1 s.active

theorem lengths (s : Lifted p) (a : LayerLetter) :
    (s.next a).full.length = s.full.length+opensAt s.full (itemSize p a) := by
  change (BFShared.step s.full (itemSize p a)).length = _
  cases h : BFShared.target s.full (itemSize p a) <;> simp [BFShared.step,opensAt,h]

theorem fold_shared (s : Lifted p) (w : List LayerLetter) :
    (w.foldl next s).full = BFShared.runFrom s.full (w.map (itemSize p)) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (s.next a)

theorem paired_step (R : Renaming) (s : Lifted p) (t : Lifted q) (a : LayerLetter)
    (ha : R.letterOn a) (hs : ∀ b ∈ stock s.live, R.keyOn b)
    (hst : (stock s.live).map R.key = stock t.live) :
    (stock (s.next a).live).map R.key = stock (t.next (R.letter a)).live ∧
      opensAt s.full (itemSize p a) = opensAt t.full (itemSize q (R.letter a)) := by
  have h := R.map_move (s.move a) ha hs
  rw [hst] at h
  exact move_unique (stock_comparable t.live t.sparse) h (t.move _)

/-- Relabeling a finite word by the weak order preserves actual shared
bin count and the tier-refined key multiset at every observed prefix. -/
theorem fold_rename (R : Renaming) (s : Lifted p) (t : Lifted q) (w : List LayerLetter)
    (hw : ∀ a ∈ w, R.letterOn a) (hs : ∀ b ∈ stock s.live, R.keyOn b)
    (hst : (stock s.live).map R.key = stock t.live) (hlen : s.full.length = t.full.length) :
    let u := w.foldl next s
    let v := (w.map R.letter).foldl next t
    (stock u.live).map R.key = stock v.live ∧ u.full.length = v.full.length := by
  induction w generalizing s t with
  | nil => exact ⟨hst,hlen⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    obtain ⟨h₁,h₂⟩ := paired_step R s t a ha hs hst
    exact ih _ _ (fun a h => hw a (List.mem_cons_of_mem _ h)) (R.move_support (s.move a) ha hs) h₁
      (by rw [lengths,lengths,hlen,h₂])

/-- Coarse observations relevant to the cutoff: the two runs have the
same bin counts and same coarse stock (including multiplicities), at
every physical prefix. Thus emptiness and the number of outer records
are unchanged under the same relabeling. -/
theorem prefix_observation_rename (p q : LayerScale) (R : Renaming) (w : List LayerLetter)
    (hw : ∀ a ∈ w, R.letterOn a) (i : ℕ) :
    let u := (w.take i).foldl next (empty p)
    let v := ((w.map R.letter).take i).foldl next (empty q)
    (BFShared.runFrom [] ((w.take i).map (itemSize p))).length =
      (BFShared.runFrom [] (((w.map R.letter).take i).map (itemSize q))).length ∧
    (u.live.map atomClass : Multiset CoarseAtom) = (v.live.map atomClass : Multiset CoarseAtom) := by
  have h := fold_rename R (empty p) (empty q) (w.take i)
    (fun a h => hw a (List.mem_of_mem_take h)) (by simp [empty,stock]) rfl rfl
  dsimp only at h ⊢
  rw [← List.map_take]
  constructor
  · simpa only [fold_shared] using h.2
  · have he := congrArg (Multiset.map coarse) h.1
    have h₁ : coarse ∘ R.key ∘ ofBox = atomClass := funext (fun b => (R.key_coarse (ofBox b)).trans (coarse_ofBox b))
    have h₂ : coarse ∘ ofBox = atomClass := funext coarse_ofBox
    simpa only [Multiset.map_map,stock,Multiset.map_coe,List.map_map,h₁,h₂] using he

end Lifted
end TierKey
end BFAsymptotic
