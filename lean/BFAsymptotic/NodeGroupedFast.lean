import BFAsymptotic.NodeGroupedStep

namespace BFAsymptotic.ExactNode
open TierKey

private theorem retarget_absent (r v : Tier) (b : TierKey) (h : recordedLayer b ≠ some r) : retargetKey r v b = b := by
  have hr {i : Tier} (he : recordedLayer b = some i) : replaceLayer r v i = i := by
    unfold replaceLayer
    apply if_neg
    intro hi
    exact h (he.trans (congrArg some hi))
  cases b with
  | mixed i => exact congrArg TierKey.mixed (hr rfl)
  | outerPair i => exact congrArg TierKey.outerPair (hr rfl)
  | single a =>
    cases a with
    | large i => exact congrArg (fun j => TierKey.single (.large j)) (hr rfl)
    | small a =>
      cases a with
      | outer i => exact congrArg (fun j => TierKey.single (.small (.outer j))) (hr rfl)
      | inner _ => rfl
  | _ => rfl

private theorem retarget_map_absent (r v : Tier) (u : List TierKey)
    (h : ∀ b ∈ u, recordedLayer b ≠ some r) : u.map (retargetKey r v) = u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.map_cons, retarget_absent r v b (h b (List.mem_cons_self ..)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

def groupNoLayer (k : ℕ) (G : OuterGroup k) : Bool :=
  match outerTag (codeType k G.rep) with
  | none => false
  | some (_,i) => (unpackTierStock 24 G.raw).all fun b => decide (recordedLayer b ≠ some i)

def constantMemberOK (r k : ℕ) (row : ℕ → PackedRow) (u : List TierKey) (j : Fin (r+1))
    (G : OuterGroup k) (a : Fin (4+2*k)) : Bool :=
  match outerTag (codeType k G.rep), outerTag (codeType k a) with
  | some (b,i), some (c,v) =>
    (b == c) && sameCellOK u i v &&
      decide ((codeGraph r k row).jump j a = (codeGraph r k row).jump j G.rep ∧
        (codeTable r k row).openings j a = (codeTable r k row).openings j G.rep)
  | _, _ => false

/-- For an unchanged output all members verify only their exact integer
jump and opening bit against one already checked representative. -/
def fastGroupOK (r k : ℕ) (row : ℕ → PackedRow) (u : List TierKey) (j : Fin (r+1))
    (G : OuterGroup k) : Bool :=
  if groupNoLayer k G then
    checkRep u k G && checkOut r k row j G.rep (unpackTierStock 24 G.raw,G.added) &&
      G.members.all (constantMemberOK r k row u j G)
  else groupOK r k row u j G

private theorem rep_sound' (u : List TierKey) (k : ℕ) (G : OuterGroup k)
    (hu : ∀ b ∈ u, keyEncodable b) (h : checkRep u k G = true) :
    eval (codeType k G.rep) u = (unpackTierStock 24 G.raw,G.added) := by
  have he : (eval (codeType k G.rep) u).1.length ≤ 24 ∧
      packTierStock (eval (codeType k G.rep) u).1 = G.raw ∧ (eval (codeType k G.rep) u).2 = G.added :=
    of_decide_eq_true h
  apply Prod.ext
  · change (eval (codeType k G.rep) u).1 = unpackTierStock 24 G.raw
    rw [← he.2.1, unpack_pack_stock _ _ he.1 (eval_encodable _ _ hu)]
  · exact he.2.2

theorem fast_group_sound (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1))
    (G : OuterGroup k) (a : Fin (4+2*k)) (hu : ∀ b ∈ s.1, keyEncodable b)
    (h : fastGroupOK r k row s.1 j G = true) (ha : a ∈ G.members) :
    fastStepOK r k row s j a = true := by
  by_cases hg : groupNoLayer k G = true
  · rw [fastGroupOK, if_pos hg] at h
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hp,ho⟩ := Bool.and_eq_true_iff.mp h₁
    have hm := List.all_eq_true.mp h₂ a ha
    unfold constantMemberOK at hm
    split at hm
    · rename_i b i c v e₁ e₂
      obtain ⟨ht,hindex⟩ := Bool.and_eq_true_iff.mp hm
      obtain ⟨hc,hcell⟩ := Bool.and_eq_true_iff.mp ht
      have he : b=c := of_decide_eq_true hc
      subst c
      obtain ⟨hi,hop⟩ := (show (codeGraph r k row).jump j a = (codeGraph r k row).jump j G.rep ∧
        (codeTable r k row).openings j a = (codeTable r k row).openings j G.rep from of_decide_eq_true hindex)
      have hmap : (unpackTierStock 24 G.raw).map (retargetKey i v) = unpackTierStock 24 G.raw := by
        apply retarget_map_absent
        unfold groupNoLayer at hg
        rw [e₁] at hg
        exact fun x hx => of_decide_eq_true (List.all_eq_true.mp hg x hx)
      have hval := eval_same_cell s.1 b i v (same_cell_sound hcell)
      rw [← outer_tag_eq e₂, ← outer_tag_eq e₁, rep_sound' _ _ _ hu hp] at hval
      have hv : eval (codeType k a) s.1 = (unpackTierStock 24 G.raw,G.added) := by
        simpa only [hmap] using hval
      change checkOut r k row j a (eval (codeType k a) s.1) = true
      rw [hv]
      unfold checkOut at ho ⊢
      dsimp only at ho ⊢
      rw [hi,hop]
      exact ho
    · cases hm
  · rw [fastGroupOK, if_neg hg] at h
    exact group_step_sound r k row s j G a hu h ha

/-- Each proposed group covers a contiguous list of indices. Equality of
concatenated lists to the exact finite alphabet certifies coverage in
linear time, retaining every original weight and jump. -/
def fastGroupedJumpsOK (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1))
    (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k)) : Bool :=
  decide (direct ++ groups.flatMap OuterGroup.members = List.finRange (4+2*k)) &&
    direct.all (fastStepOK r k row s j) && groups.all (fastGroupOK r k row s.1 j)

theorem fast_grouped_jumps_sound (r k : ℕ) (row : ℕ → PackedRow) (s : NodeStock) (j : Fin (r+1))
    (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k))
    (hu : ∀ b ∈ s.1, keyEncodable b)
    (h : fastGroupedJumpsOK r k row s j direct groups = true) (a : Fin (4+2*k)) :
    fastStepOK r k row s j a = true := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₁
  have he : direct ++ groups.flatMap OuterGroup.members = List.finRange (4+2*k) := of_decide_eq_true h₃
  have hc : a ∈ direct ++ groups.flatMap OuterGroup.members := he.symm ▸ (by simp : a ∈ List.finRange (4+2*k))
  rcases List.mem_append.mp hc with ha | hb
  · exact List.all_eq_true.mp h₄ a ha
  · obtain ⟨G,hG,hm⟩ := List.mem_flatMap.mp hb
    exact fast_group_sound r k row s j G a hu (List.all_eq_true.mp h₂ G hG) hm

def rowGroupedFastOK (C : BoundaryCache) (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ)
    (memo : ClockMemo) (j : Fin (r+1)) (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k)) : Bool :=
  let g := codeGraph r k row
  let T := codeTable r k row
  let s := g.stock j
  (cachedBoundaryOK C (hint j.val) s (T.terminal j) &&
    (stopNode 3 s || fastGroupedJumpsOK r k row s j direct groups)) && fastPackedOK r k row H memo j

theorem row_grouped_fast_sound (C : BoundaryCache) (hc : ∀ i < C.length, cacheEntryOK C i = true)
    (hint : ℕ → ℕ) (r k : ℕ) (row : ℕ → PackedRow) (H : ℕ) (memo : ClockMemo) (hm : memo.Valid k H)
    (j : Fin (r+1)) (direct : List (Fin (4+2*k))) (groups : List (OuterGroup k))
    (h : rowGroupedFastOK C hint r k row H memo j direct groups = true) : rowPackedOK r k row H j = true := by
  apply row_fast_sound C hc hint r k row H memo hm j
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb,h₃⟩ := Bool.and_eq_true_iff.mp h₁
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb, ?_⟩,h₂⟩
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp h₃ with hs | hg
  · exact Or.inl hs
  · refine Or.inr (List.all_eq_true.mpr fun a _ => ?_)
    exact fast_grouped_jumps_sound r k row ((codeGraph r k row).stock j) j direct groups
      (decoder_stock_encodable 24 (row j.val).stock) hg a

/-- The integer group description is a hint. All fields are decoded to
indices and each member must still pass the exact coverage and step tests. -/
def groupsFromCode (k : ℕ) : ℕ → ℕ → List (OuterGroup k)
  | 0, _ => []
  | n+1, packed =>
    if packed = 0 then [] else
      let x := packed % 2^288
      let i := x % 64
      let count := x/64 % 64
      let opened := x/4096 % 2
      let raw := x/8192
      ⟨Fin.ofNat _ i,(List.range' i count).map (Fin.ofNat _),raw,opened⟩ ::
        groupsFromCode k n (packed/2^288)

end BFAsymptotic.ExactNode
