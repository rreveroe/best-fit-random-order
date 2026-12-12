import BFAsymptotic.NodeTierCells

namespace BFAsymptotic.ExactNode
open TierKey

/-- Generated groups may overlap. This does not redistribute probability:
weights and all actual indices still enter the old exact recurrence.
Groups are only hints for avoiding repeated exact selection. -/
structure OuterGroup (k : ℕ) where
  rep : Fin (4+2*k)
  members : List (Fin (4+2*k))
  raw : ℕ
  added : ℕ

def outerTag : LayerLetter → Option (Bool × Tier)
  | .large i => some (true,i)
  | .small (.outer i) => some (false,i)
  | .small (.inner _) => none

theorem outer_tag_eq {a : LayerLetter} {large : Bool} {i : Tier} (h : outerTag a = some (large,i)) :
    a = outerArrival large i := by
  cases a with
  | large j =>
    change some (true,j) = some (large,i) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Option.some.inj h)
    subst large; subst i; rfl
  | small a =>
    cases a with
    | inner _ => cases h
    | outer j =>
      change some (false,j) = some (large,i) at h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Option.some.inj h)
      subst large; subst i; rfl

/-- Same computation as `fastStepOK`, using an exact raw output provided
separately. The rest of the check is not shared across different jumps. -/
def checkOut (r k : ℕ) (row : ℕ → PackedRow) (j : Fin (r+1)) (a : Fin (4+2*k))
    (out : List TierKey × ℕ) : Bool :=
  let dst := (sealStock 3 (canonical out.1,true)).1
  let t := (codeGraph r k row).jump j a
  decide (dst.length ≤ 24 ∧ t.val ≠ 0 ∧ (row t.val).stock = packTierStock dst ∧ (codeTable r k row).openings j a = out.2)

def checkRep (u : List TierKey) (k : ℕ) (G : OuterGroup k) : Bool :=
  let out := eval (codeType k G.rep) u
  decide (out.1.length ≤ 24 ∧ packTierStock out.1 = G.raw ∧ out.2 = G.added)

private theorem check_rep_sound (u : List TierKey) (k : ℕ) (G : OuterGroup k)
    (hu : ∀ b ∈ u, keyEncodable b) (h : checkRep u k G = true) :
    eval (codeType k G.rep) u = (unpackTierStock 24 G.raw,G.added) := by
  have he : (eval (codeType k G.rep) u).1.length ≤ 24 ∧
      packTierStock (eval (codeType k G.rep) u).1 = G.raw ∧ (eval (codeType k G.rep) u).2 = G.added :=
    of_decide_eq_true h
  apply Prod.ext
  · change (eval (codeType k G.rep) u).1 = unpackTierStock 24 G.raw
    rw [← he.2.1, unpack_pack_stock _ _ he.1 (eval_encodable _ _ hu)]
  · exact he.2.2

/-- Try the archived representative's computation for one proposed
member. Class, weak-order cell and the exact candidate target are still
checked. The opcode `added` must agree with the real representative. -/
def memberOK (r k : ℕ) (row : ℕ → PackedRow) (u : List TierKey) (j : Fin (r+1))
    (G : OuterGroup k) (a : Fin (4+2*k)) : Bool :=
  match outerTag (codeType k G.rep), outerTag (codeType k a) with
  | some (b,i), some (c,v) =>
    (b == c) && sameCellOK u i v &&
      checkOut r k row j a ((unpackTierStock 24 G.raw).map (retargetKey i v),G.added)
  | _, _ => false

def groupOK (r k : ℕ) (row : ℕ → PackedRow) (u : List TierKey) (j : Fin (r+1))
    (G : OuterGroup k) : Bool := checkRep u k G && G.members.all (memberOK r k row u j G)

theorem group_step_sound (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1))
    (G : OuterGroup k) (a : Fin (4+2*k)) (hu : ∀ b ∈ s.1, keyEncodable b)
    (hh : groupOK r k row s.1 j G = true) (ha : a ∈ G.members) :
    fastStepOK r k row s j a = true := by
  obtain ⟨hp,hm⟩ := Bool.and_eq_true_iff.mp hh
  have he := check_rep_sound s.1 k G hu hp
  have h := List.all_eq_true.mp hm a ha
  unfold memberOK at h
  split at h
  · rename_i b i c v e₁ e₂
    obtain ⟨hh,hout⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hc,hcell⟩ := Bool.and_eq_true_iff.mp hh
    have hbc : b=c := of_decide_eq_true hc
    subst c
    have ha := outer_tag_eq e₂
    have hb := outer_tag_eq e₁
    have heval := eval_same_cell s.1 b i v (same_cell_sound hcell)
    rw [← ha, ← hb, he] at heval
    unfold fastStepOK
    change checkOut r k row j a (eval (codeType k a) s.1) = true
    rw [heval]
    exact hout
  · cases h

/-- Independent checking remains available for inner letters or any
outer letter not put into a group. Every index is covered by one of the
two routes; no group replaces or changes the exact recurrence's weights. -/
def groupedJumpsOK (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1))
    (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k)) : Bool :=
  let covered := direct ++ groups.flatMap OuterGroup.members
  ((List.finRange (4+2*k)).all fun a => decide (a ∈ covered)) &&
    direct.all (fastStepOK r k row s j) && groups.all (groupOK r k row s.1 j)

theorem grouped_jumps_sound (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1))
    (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k))
    (hu : ∀ b ∈ s.1, keyEncodable b)
    (h : groupedJumpsOK r k row s j direct groups = true) (a : Fin (4+2*k)) :
    fastStepOK r k row s j a = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₁
  have hc : a ∈ direct ++ groups.flatMap OuterGroup.members :=
    of_decide_eq_true (List.all_eq_true.mp h₃ a (by simp))
  rcases List.mem_append.mp hc with ha | hb
  · exact List.all_eq_true.mp h₄ a ha
  · obtain ⟨G,hG,hm⟩ := List.mem_flatMap.mp hb
    exact group_step_sound r k row s j G a hu (List.all_eq_true.mp h₂ G hG) hm

/-- A row checker with shared exact selection. The packed arithmetic and
archived boundary still run on the same encoded graph. -/
def rowGroupedOK (C : BoundaryCache) (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ)
    (memo : ClockMemo) (j : Fin (r+1)) (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  (cachedBoundaryOK C (hint j.val) s (T.terminal j) &&
    (stopNode 3 s || groupedJumpsOK r k row s j direct groups)) && fastPackedOK r k row H memo j

theorem row_grouped_sound (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (memo : ClockMemo) (hm : memo.Valid k H)
    (j : Fin (r+1)) (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k))
    (h : rowGroupedOK C hint r k row H memo j direct groups = true) : rowPackedOK r k row H j = true := by
  apply row_fast_sound C hc hint r k row H memo hm j
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,h₃⟩ := Bool.and_eq_true_iff.mp h₁
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb, ?_⟩,h₂⟩
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp h₃ with hs | hg
  · exact Or.inl hs
  · refine Or.inr (List.all_eq_true.mpr fun a _ => ?_)
    exact grouped_jumps_sound r k row ((codeGraph r k row).stock j) j direct groups
      (decoder_stock_encodable 24 (row j.val).stock) hg a

end BFAsymptotic.ExactNode
