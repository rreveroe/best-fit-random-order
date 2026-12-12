import BFAsymptotic.TierCut

namespace BFAsymptotic.TierKey

private def subRank : TierKey → ℤ
  | .mixed i => i.val
  | .triple z => z
  | _ => 0

private theorem precedes_iff_rank (b c : TierKey) : precedes b c ↔
    b.phase < c.phase ∨ b.phase = c.phase ∧ subRank b < subRank c := by
  cases b <;> cases c <;> simp [precedes,phase,coarse,CoarseAtom.phase,subRank]

instance (b c : TierKey) : Decidable (precedes b c) := by
  unfold precedes
  cases b <;> cases c <;> infer_instance

private theorem before_trans {x y z : TierKey} (hxy : precedes x y) (hyz : precedes y z) : precedes x z := by
  rw [precedes_iff_rank] at *
  rcases hxy with h | ⟨h,hs⟩ <;> rcases hyz with g | ⟨g,gs⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · exact Or.inr ⟨h.trans g,hs.trans gs⟩

/-- Exact key choice, using arbitrary order on equal effective keys. In
reachable stocks, a tie between eligible distinct keys in a low phase
cannot occur, by sparse singleton/pair uniqueness. -/
def pick (a : LayerLetter) : List TierKey → Option TierKey
  | [] => none
  | b::s =>
    if fits a b then
      match pick a s with
      | none => some b
      | some c => if precedes c b then some c else some b
    else pick a s

private def IsPick (a : LayerLetter) (s : List TierKey) : Option TierKey → Prop
  | none => ∀ c ∈ s, ¬fits a c
  | some b => b ∈ s ∧ fits a b ∧ ∀ c ∈ s, fits a c → ¬precedes c b

private theorem pick_spec (a : LayerLetter) (s : List TierKey) : IsPick a s (pick a s) := by
  induction s with
  | nil => simp [pick,IsPick]
  | cons b s ih =>
    by_cases hb : fits a b
    · rw [pick,if_pos hb]
      cases he : pick a s with
      | none =>
        rw [he] at ih
        refine ⟨by simp,hb,?_⟩
        intro c hc hcf hh
        rcases List.mem_cons.mp hc with rfl | hc
        · simp [precedes_iff_rank] at hh
        · exact ih c hc hcf
      | some d =>
        rw [he] at ih
        obtain ⟨hd,hdf,hm⟩ := ih
        change IsPick a (b::s) (if precedes d b then some d else some b)
        by_cases h : precedes d b
        · rw [if_pos h]
          refine ⟨List.mem_cons_of_mem _ hd,hdf,?_⟩
          intro c hc hcf hh
          rcases List.mem_cons.mp hc with rfl | hc
          · have hbad := before_trans h hh
            simp [precedes_iff_rank] at hbad
          · exact hm _ hc hcf hh
        · rw [if_neg h]
          refine ⟨by simp,hb,?_⟩
          intro c hc hcf hh
          rcases List.mem_cons.mp hc with rfl | hc
          · simp [precedes_iff_rank] at hh
          · have hg : ¬precedes c d := hm _ hc hcf
            rw [precedes_iff_rank] at h hg hh
            omega
    · rw [pick,if_neg hb]
      cases he : pick a s with
      | none =>
        rw [he] at ih
        intro c hc hcf
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hb hcf
        · exact ih _ hc hcf
      | some d =>
        rw [he] at ih
        obtain ⟨hd,hdf,hm⟩ := ih
        refine ⟨List.mem_cons_of_mem _ hd,hdf,?_⟩
        intro c hc hcf
        rcases List.mem_cons.mp hc with rfl | hc
        · exact False.elim (hb hcf)
        · exact hm _ hc hcf

/-- Computable transition that retains no real loads. Counts and effective
next stocks are nevertheless certified against the actual shared BF step. -/
def eval (a : LayerLetter) (s : List TierKey) : List TierKey × ℕ :=
  match pick a s with
  | none => (.single a::s,1)
  | some b => (s.erase b ++ (after b a).toList,0)

theorem eval_move (a : LayerLetter) (s : List TierKey) :
    Move a (s : Bag) ((eval a s).1 : Bag) (eval a s).2 := by
  have h := pick_spec a s
  cases he : pick a s with
  | none =>
    rw [he] at h
    exact (show eval a s = (.single a::s,1) from by simp [eval,he]) ▸
      (Move.openBin (s : Bag) h)
  | some b =>
    rw [he] at h
    obtain ⟨hb,hf,hm⟩ := h
    have hr : eval a s = (s.erase b ++ (after b a).toList,0) := by simp [eval,he]
    rw [hr,← Multiset.coe_add,← Multiset.coe_erase]
    exact Move.place _ _ hb hf hm

theorem eval_refines {p : LayerScale} (s : Lifted p) (a : LayerLetter) (u : List TierKey)
    (h : (u : Bag) = stock s.live) :
    ((eval a u).1 : Bag) = stock (s.next a).live ∧
      (eval a u).2 = opensAt s.full (LiveLayerBox.itemSize p a) := by
  have he := eval_move a u
  rw [h] at he
  exact move_unique (stock_comparable _ s.sparse) he (s.move a)

/-- Processing effective keys accumulates actual openings while the
closed physical boxes are carried only in the correctness theorem. -/
def keyCode : TierKey → ℕ
  | .triple z => (z+64).toNat % 128
  | .mixed i => 128+i.val
  | .innerPair j k => 384+4*j.val+k.val
  | .outerPair i => 400+i.val
  | .single (.small (.inner j)) => 656+j.val
  | .single (.small (.outer i)) => 660+i.val
  | .single (.large i) => 916+i.val

private def insertKey (b : TierKey) : List TierKey → List TierKey
  | [] => [b]
  | c::u => if keyCode b ≤ keyCode c then b::c::u else c::insertKey b u

private theorem insert_perm (b : TierKey) (u : List TierKey) : List.Perm (insertKey b u) (b::u) := by
  induction u with
  | nil => exact .refl _
  | cons c u ih =>
    simp only [insertKey]
    split
    · exact .refl _
    · exact (ih.cons c).trans (.swap b c u)

def canonical : List TierKey → List TierKey
  | [] => []
  | b::u => insertKey b (canonical u)

theorem canonical_bag (u : List TierKey) : (canonical u : Bag) = (u : Bag) := by
  apply Multiset.coe_eq_coe.mpr
  induction u with
  | nil => exact .nil
  | cons a u ih => exact (insert_perm a (canonical u)).trans (ih.cons a)

def observeEval (s : List TierKey × ℕ) (a : LayerLetter) : List TierKey × ℕ :=
  let t := eval a s.1
  (canonical t.1,s.2+t.2)

theorem fold_eval_refines {p : LayerScale} (s : Lifted p) (u : List TierKey × ℕ) (w : List LayerLetter)
    (h : (u.1 : Bag) = stock s.live) (hc : u.2 = s.full.length) :
    let t := w.foldl observeEval u
    let v := w.foldl Lifted.next s
    (t.1 : Bag) = stock v.live ∧ t.2 = v.full.length := by
  induction w generalizing s u with
  | nil => exact ⟨h,hc⟩
  | cons a w ih =>
    obtain ⟨hst,ho⟩ := eval_refines s a u.1 h
    exact ih (s.next a) (observeEval u a) ((canonical_bag _).trans hst) (by
      change u.2 + (eval a u.1).2 = (s.next a).full.length
      rw [Lifted.lengths,hc,ho])

/-- Integer openings and coarse keys at every step of the finite
calculator are exactly the observations of the real shared BF run. -/
theorem eval_same_observation (p : LayerScale) (w : List LayerLetter) (i : ℕ) :
    let t := (w.take i).foldl observeEval ([],0)
    (t.2,(t.1.map coarse : Multiset CoarseAtom)) = observation p w i := by
  obtain ⟨h,hc⟩ := fold_eval_refines (Lifted.empty p) ([],0) (w.take i) rfl rfl
  have hm := congrArg (Multiset.map coarse) h
  have he : coarse ∘ ofBox = atomClass := funext coarse_ofBox
  exact Prod.ext hc (by simpa only [Multiset.map_coe,stock,List.map_map,he] using hm)

end BFAsymptotic.TierKey
