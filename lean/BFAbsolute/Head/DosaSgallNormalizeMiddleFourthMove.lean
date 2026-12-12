import BFAbsolute.Head.DosaSgallNormalizeMiddleFourthMeasure

/-! Tagged reordering, and the same-row merge, for Lemma 4.1(iv). -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

/-- The pair moves across a no-opening gap without changing any surviving
rank. The labels in the common suffix therefore keep their exact receipts. -/
theorem postpone_pair_tagged_splice {α : Type*} (size : α → ℝ) (s : State)
    (a b : α) (g v : List α) (hx : size a ≤ 1 / 2) (hg : ∀ a ∈ g, 0 ≤ size a)
    (h₁ : target s (size a) = none)
    (h₂ : target (s ++ [size a]) (size b) = some (lastSlot s (size a)))
    (hgap : ∀ z ∈ taggedRun size (s ++ [size a + size b]) g, z.2 ≠ s.length)
    (hlen : (runFrom (s ++ [size a + size b]) (g.map size)).length = s.length + 1) :
    let T := runFrom (s ++ [size a + size b]) (g.map size)
    taggedRun size s (g ++ a :: b :: v) =
      taggedRun size (s ++ [size a + size b]) g ++
        (a, s.length) :: (b, s.length) :: taggedRun size T v ∧
    taggedRun size s (a :: b :: (g ++ v)) =
      (a, s.length) :: (b, s.length) :: (taggedRun size (s ++ [size a + size b]) g ++ taggedRun size T v) ∧
    runFrom s ((g ++ a :: b :: v).map size) = runFrom s ((a :: b :: (g ++ v)).map size) := by
  dsimp only
  let U := runFrom s (g.map size)
  let T := runFrom (s ++ [size a + size b]) (g.map size)
  have hs : step s (size a) = s ++ [size a] := by simp [step, h₁]
  have hss : step (s ++ [size a]) (size b) = s ++ [size a + size b] := by
    simp only [step, h₂]
    have he : (s ++ [size a]).get (lastSlot s (size a)) = size a := by
      simp [lastSlot, List.get_eq_getElem, List.getElem_append_right]
    rw [he]
    simp [lastSlot, List.set_append_right]
  obtain ⟨hX, hY, hUlen, hcut⟩ :=
    postpone_opening_pair_before_third_targets size s (size a) (size b) g hx hg h₁ h₂ hgap hlen
  change target U (size a) = none at hX
  change target (U ++ [size a]) (size b) = some (lastSlot U (size a)) at hY
  change U.length = s.length at hUlen
  have hu : step U (size a) = U ++ [size a] := by simp [step, hX]
  have hskip := (replay_after_erase size (s ++ [size a + size b]) g s.length).2
  have hErase : (s ++ [size a + size b]).eraseIdx s.length = s := by
    rw [List.eraseIdx_append_of_length_le le_rfl]
    simp
  rw [hErase, survivingWord_all _ _ hgap, taggedRun_labels, survivingTags_all _ _ hgap] at hskip
  have hG : taggedRun size s g = taggedRun size (s ++ [size a + size b]) g := by
    rw [hskip]
    conv_rhs => rw [← List.map_id (l := taggedRun size (s ++ [size a + size b]) g)]
    apply List.map_congr_left
    intro z hz
    have hl := taggedRun_index_lt size (s ++ [size a + size b]) g hz
    rw [hlen] at hl
    have hn := hgap z hz
    have hr := show ¬s.length < z.2 by omega
    simp [eraseRank, hr]
  have hXa : targetIndex U (size a) = s.length := by simp [targetIndex, hX, hUlen]
  have hYb : targetIndex (U ++ [size a]) (size b) = s.length := by
    simp [targetIndex, hY, lastSlot, hUlen]
  have hXa' : targetIndex s (size a) = s.length := by simp [targetIndex, h₁]
  have hYb' : targetIndex (s ++ [size a]) (size b) = s.length := by simp [targetIndex, h₂, lastSlot]
  refine ⟨?_, ?_, ?_⟩
  · rw [taggedRun_append, hG]
    change _ ++ (a, targetIndex U (size a)) :: (b, targetIndex (step U (size a)) (size b)) ::
      taggedRun size (step (step U (size a)) (size b)) v = _
    have ht : step (step U (size a)) (size b) = T := hcut
    have ht' : step (U ++ [size a]) (size b) = T := by simpa only [hu] using ht
    rw [hXa, hu, hYb, ht']
  · change (a, targetIndex s (size a)) :: (b, targetIndex (step s (size a)) (size b)) ::
      taggedRun size (step (step s (size a)) (size b)) (g ++ v) = _
    rw [hXa', hs, hYb', hss, taggedRun_append]
  · rw [List.map_append, runFrom_append]
    change runFrom (step (step U (size a)) (size b)) (v.map size) =
      runFrom (step (step s (size a)) (size b)) ((g ++ v).map size)
    rw [hs, hss, List.map_append, runFrom_append]
    exact congrArg (fun z => runFrom z (v.map size)) hcut

set_option maxHeartbeats 600000 in
/-- Both merging alternatives after the no-opening gap. The equality is of
ordered states, so it transports exactly through any common suffix. -/
theorem merge_opening_triple_with_gap {α : Type*} (size : α → ℝ) (s : State) (a b c : α)
    (g : List α) (hx : size a ≤ 1 / 2) (hc : 0 ≤ size c) (hg : ∀ a ∈ g, 0 ≤ size a)
    (h₁ : target s (size a) = none)
    (h₂ : target (s ++ [size a]) (size b) = some (lastSlot s (size a)))
    (hgap : ∀ z ∈ taggedRun size (s ++ [size a + size b]) g, z.2 ≠ s.length)
    (hlen : (runFrom (s ++ [size a + size b]) (g.map size)).length = s.length + 1)
    (h₃ : target (runFrom (s ++ [size a + size b]) (g.map size)) (size c) =
      some ⟨s.length, by omega⟩) :
    let U := runFrom s (g.map size)
    let T := runFrom (s ++ [size a + size b]) (g.map size)
    runFrom U [size a + size c, size b] = step T (size c) ∧
    runFrom U [size a, size b + size c] = step T (size c) := by
  dsimp only
  let U := runFrom s (g.map size)
  let T := runFrom (s ++ [size a + size b]) (g.map size)
  obtain ⟨hX, hY, hUlen, hcut⟩ :=
    postpone_opening_pair_before_third_targets size s (size a) (size b) g hx hg h₁ h₂ hgap hlen
  change runFrom U [size a, size b] = T at hcut
  change target U (size a) = none at hX
  change target (U ++ [size a]) (size b) = some (lastSlot U (size a)) at hY
  change U.length = s.length at hUlen
  have hu : step U (size a) = U ++ [size a] := by simp [step, hX]
  have hss : step (U ++ [size a]) (size b) = U ++ [size a + size b] := by
    simp only [step, hY]
    have he : (U ++ [size a]).get (lastSlot U (size a)) = size a := by
      simp [lastSlot, List.get_eq_getElem, List.getElem_append_right]
    rw [he]
    simp [lastSlot, List.set_append_right]
  have ht : U ++ [size a + size b] = T := by
    change step (step U (size a)) (size b) = T at hcut
    rwa [hu, hss] at hcut
  have h₃' : target (U ++ [size a + size b]) (size c) = some (lastSlot U (size a + size b)) := by
    -- Compare the index via its value, avoiding dependent casts of the target.
    have aux (S : State) (hS : S = U ++ [size a + size b]) (i : Fin S.length)
        (hi : i.val = s.length) (h : target S (size c) = some i) :
        target (U ++ [size a + size b]) (size c) = some (lastSlot U (size a + size b)) := by
      subst S
      rw [h]
      congr 1
      exact Fin.ext (hi.trans hUlen.symm)
    exact aux T ht.symm _ rfl h₃
  have hn : runFrom U [size a, size b, size c] = step T (size c) := by
    change step (runFrom U [size a, size b]) (size c) = _
    rw [hcut]
  exact ⟨(merge_opening_triple_first U (size a) (size b) (size c) hx hc hX hY h₃').symm.trans hn,
    (merge_opening_triple_second U (size a) (size b) (size c) hx hc hX hY h₃').symm.trans hn⟩

/-- The two same-optimal-row alternatives of (iv) on a rational violation.
The old first pair may have a gap before its third receipt. Both merges
preserve the exact count, keep the old rows feasible, and remove one item. -/
theorem normalize_opening_triple_with_gap (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (p : Label I → Fin (opt I)) (hp : ∀ m, rowLoad I p m ≤ 1)
    (l g r : List (Label I)) (a b c : Label I)
    (hw : word I π = l ++ ([a, b] ++ g ++ [c]) ++ r)
    (ha : I.size a ≤ 1 / 2) (he : p a = p c ∨ p b = p c)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (h₂ : target (runFrom [] (l.map I.size) ++ [I.size a]) (I.size b) =
      some (lastSlot (runFrom [] (l.map I.size)) (I.size a)))
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a + I.size b]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (hlen : (runFrom (runFrom [] (l.map I.size) ++ [I.size a + I.size b]) (g.map I.size)).length =
      (runFrom [] (l.map I.size)).length + 1)
    (h₃ : target (runFrom (runFrom [] (l.map I.size) ++ [I.size a + I.size b]) (g.map I.size)) (I.size c) =
      some ⟨(runFrom [] (l.map I.size)).length, by omega⟩) :
    ∃ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) ∧
      bins J σ = bins I π ∧ Feasible J (opt I) ∧ J.n < I.n ∧ ¬ bins J σ ≤ (17 * opt J) / 10 := by
  let s := runFrom [] (l.map I.size)
  let T := runFrom (s ++ [I.size a + I.size b]) (g.map I.size)
  change T.length = s.length + 1 at hlen
  let i : Fin T.length := ⟨s.length, by omega⟩
  change target T (I.size c) = some i at h₃
  have hnd : ([a, b] ++ g ++ [c]).Nodup := by
    have hh : (l ++ ([a, b] ++ g ++ [c]) ++ r).Nodup := hw ▸ List.nodup_ofFn_ofInjective π.injective
    exact hh.of_append_left.of_append_right
  have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
  have hag : a ∉ g := fun h => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hbg : b ∉ g := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (List.mem_append_left _ h)
  have hcn : c ∉ g ++ [a, b] := by
    intro hc
    have hca : c ∈ [a, b] ++ g := List.perm_append_comm.mem_iff.mp hc
    exact (List.disjoint_of_nodup_append hnd) hca (by simp)
  have hsub : ∃ P, P.Sublist ([a, b] ++ g ++ [c]) ∧ (g ++ [a, b]).Perm P :=
    ⟨[a, b] ++ g, List.sublist_append_left _ _, List.perm_append_comm⟩
  have hm := merge_opening_triple_with_gap I.size s a b c g ha (I.size_pos c).le
    (fun z _ => (I.size_pos z).le) h₁ h₂ hgap hlen h₃
  have hLoad := (replay_opening_gap I.size s (I.size a + I.size b) g hgap).2
  have hfit := ((target_eq_some_iff _ _ _).mp h₃).1
  have hget : T.get i = I.size a + I.size b := by
    change load T i.val = _ at hLoad
    rwa [load_eq_get] at hLoad
  rw [hget] at hfit
  have hs : step s (I.size a) = s ++ [I.size a] := by simp [step, s, h₁]
  have hss : step (s ++ [I.size a]) (I.size b) = s ++ [I.size a + I.size b] := by
    change target (s ++ [I.size a]) (I.size b) = some (lastSlot s (I.size a)) at h₂
    simp only [step, h₂]
    have he : (s ++ [I.size a]).get (lastSlot s (I.size a)) = I.size a := by
      simp [lastSlot, List.get_eq_getElem, List.getElem_append_right]
    change (s ++ [I.size a]).set s.length ((s ++ [I.size a]).get (lastSlot s (I.size a)) + I.size b) = _
    rw [he]
    simp [List.set_append_right]
  rcases he with he | he
  · apply merge_block_perm_violation I π hrat hbad p hp l ([a, b] ++ g ++ [c]) (g ++ [a, b]) r a c hw hsub
      (by simp) (by simp) (by simp) (by simp) hcn he (by linarith [I.size_pos b])
    rw [List.map_append, map_mergedSize_of_absent _ _ _ _ hag, runFrom_append]
    simp only [List.map_cons, List.map_nil, mergedSize, if_neg hab.symm]
    rw [List.map_append, List.map_append, runFrom_append, runFrom_append]
    change (runFrom (runFrom s (g.map I.size)) [I.size a + I.size c, I.size b]).Perm
      (step (runFrom (step (step s (I.size a)) (I.size b)) (g.map I.size)) (I.size c))
    rw [hs, hss]
    exact List.Perm.of_eq hm.1
  · apply merge_block_perm_violation I π hrat hbad p hp l ([a, b] ++ g ++ [c]) (g ++ [a, b]) r b c hw hsub
      (by simp) (by simp) (by simp) (by simp) hcn he (by linarith [I.size_pos a])
    rw [List.map_append, map_mergedSize_of_absent _ _ _ _ hbg, runFrom_append]
    simp only [List.map_cons, List.map_nil, mergedSize, if_neg hab]
    rw [List.map_append, List.map_append, runFrom_append, runFrom_append]
    change (runFrom (runFrom s (g.map I.size)) [I.size a, I.size b + I.size c]).Perm
      (step (runFrom (step (step s (I.size a)) (I.size b)) (g.map I.size)) (I.size c))
    rw [hs, hss]
    exact List.Perm.of_eq hm.2

/-- First three actual labels of a BF rank, if it has at least three receipts. -/
def openingTripleAt {α : Type*} (q : ℕ) (t : List (α × ℕ)) : Option (α × α × α) :=
  match rankFiber q t with
  | a :: b :: c :: _ => some (a, b, c)
  | _ => none

private theorem mem_rankFiber_label {α : Type*} (q : ℕ) (t : List (α × ℕ)) (a : α)
    (h : a ∈ rankFiber q t) : a ∈ t.map Prod.fst := by
  obtain ⟨z, hz, hf⟩ := List.mem_filterMap.mp h
  by_cases he : z.2 = q
  · have ha : z.1 = a := by simpa [he] using hf
    exact List.mem_map.mpr ⟨z, hz, ha⟩
  · simp [he] at hf

/-- At the cut of an adjacent first pair, the actual fibre tags recover the
opening and second-selection decisions directly. -/
theorem fourth_cut_opening_checks (I : Instance) (π : Order I)
    (l g r : List (Label I)) (a b c : Label I)
    (hw : word I π = l ++ ([a, b] ++ g ++ [c]) ++ r)
    (htrip : openingTripleAt (runFrom [] (l.map I.size)).length (taggedRun I.size [] (word I π)) = some (a, b, c)) :
    let s := runFrom [] (l.map I.size)
    target s (I.size a) = none ∧
      target (s ++ [I.size a]) (I.size b) = some (lastSlot s (I.size a)) := by
  dsimp only
  let s := runFrom [] (l.map I.size)
  let q := s.length
  let t := taggedRun I.size [] (word I π)
  have hp : openingPairAt q t = some (a, b) := by
    change openingTripleAt q t = _ at htrip
    unfold openingTripleAt at htrip
    unfold openingPairAt
    split at htrip
    next a' b' c' w he =>
      have hEq : (a', b', c') = (a, b, c) := Option.some.inj htrip
      cases hEq
      simp [he]
    next => simp at htrip
  obtain ⟨ham, hbm⟩ := openingPair_members hp
  have hx : t = taggedRun I.size [] l ++
      (a, targetIndex s (I.size a)) :: (b, targetIndex (step s (I.size a)) (I.size b)) ::
      taggedRun I.size (step (step s (I.size a)) (I.size b)) (g ++ c :: r) := by
    change taggedRun I.size [] (word I π) = _
    rw [hw]
    simp only [List.append_assoc, List.cons_append]
    rw [taggedRun_append]
    rfl
  have hn : (t.map Prod.fst).Nodup := by
    change ((taggedRun I.size [] (word I π)).map Prod.fst).Nodup
    rw [taggedRun_labels]
    exact List.nodup_ofFn_ofInjective π.injective
  have haM : (a, targetIndex s (I.size a)) ∈ t := by rw [hx]; simp
  have hbM : (b, targetIndex (step s (I.size a)) (I.size b)) ∈ t := by rw [hx]; simp
  have ha : targetIndex s (I.size a) = q := congrArg Prod.snd (List.inj_on_of_nodup_map hn haM ham rfl)
  have hb : targetIndex (step s (I.size a)) (I.size b) = q := congrArg Prod.snd (List.inj_on_of_nodup_map hn hbM hbm rfl)
  have h₁ : target s (I.size a) = none := by
    cases ht : target s (I.size a) with
    | none => rfl
    | some i =>
      have he : i.val = s.length := by simpa [targetIndex, ht, q] using ha
      exact ((Nat.ne_of_lt i.isLt) he).elim
  have hs : step s (I.size a) = s ++ [I.size a] := by simp [step, h₁]
  rw [hs] at hb
  refine ⟨h₁, ?_⟩
  cases ht : target (s ++ [I.size a]) (I.size b) with
  | none => simp [targetIndex, ht, q] at hb
  | some i =>
    have he : i.val = s.length := by simpa [targetIndex, ht, q] using hb
    exact congrArg some (Fin.ext he)

/-- Recover the replay hypotheses from (iv)'s real trace cut once (iii) gives
adjacent opening labels. The no-new-bin premise is expressed by the actual
state length just before the third arrival, not by an invented gap state. -/
theorem fourth_gap_premises (I : Instance) (π : Order I)
    (l g r : List (Label I)) (a b c : Label I)
    (hw : word I π = l ++ ([a, b] ++ g ++ [c]) ++ r)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (h₂ : target (runFrom [] (l.map I.size) ++ [I.size a]) (I.size b) =
      some (lastSlot (runFrom [] (l.map I.size)) (I.size a)))
    (htrip : openingTripleAt (runFrom [] (l.map I.size)).length (taggedRun I.size [] (word I π)) = some (a, b, c))
    (hbefore : (stateAfter I π (l.length + 2 + g.length)).length = (runFrom [] (l.map I.size)).length + 1) :
    let s := runFrom [] (l.map I.size)
    let T := runFrom (s ++ [I.size a + I.size b]) (g.map I.size)
    (∀ z ∈ taggedRun I.size (s ++ [I.size a + I.size b]) g, z.2 ≠ s.length) ∧
    ∃ hlen : T.length = s.length + 1, target T (I.size c) = some ⟨s.length, by omega⟩ := by
  dsimp only
  let s := runFrom [] (l.map I.size)
  let T := runFrom (s ++ [I.size a + I.size b]) (g.map I.size)
  let u := taggedRun I.size [] l
  let G := taggedRun I.size (s ++ [I.size a + I.size b]) g
  let v := taggedRun I.size (step T (I.size c)) r
  let d := targetIndex T (I.size c)
  let q := s.length
  have hsplit : word I π = (l ++ [a, b] ++ g) ++ (c :: r) := by simp [hw, List.append_assoc]
  have hs : step s (I.size a) = s ++ [I.size a] := by simp [step, s, h₁]
  have hss : step (s ++ [I.size a]) (I.size b) = s ++ [I.size a + I.size b] := by
    change target (s ++ [I.size a]) (I.size b) = some (lastSlot s (I.size a)) at h₂
    simp only [step, h₂]
    have he : (s ++ [I.size a]).get (lastSlot s (I.size a)) = I.size a := by
      simp [lastSlot, List.get_eq_getElem, List.getElem_append_right]
    rw [he]
    simp [lastSlot, List.set_append_right]
  have hpre : stateAfter I π (l.length + 2 + g.length) = T := by
    have ht : (word I π).take (l.length + 2 + g.length) = l ++ [a, b] ++ g := by
      rw [hsplit]
      have he : l.length + 2 + g.length = (l ++ [a, b] ++ g).length := by simp; omega
      rw [he, List.take_append_of_le_length le_rfl, List.take_length]
    rw [stateAfter, ht]
    simp only [List.map_append, runFrom_append]
    change runFrom (step (step s (I.size a)) (I.size b)) (g.map I.size) = T
    rw [hs, hss]
  have hlen : T.length = q + 1 := hpre ▸ hbefore
  have htape : taggedRun I.size [] (word I π) = u ++ (a, q) :: (b, q) :: (G ++ (c, d) :: v) := by
    rw [hw]
    simp only [List.append_assoc, List.cons_append]
    rw [taggedRun_append]
    change u ++ (a, targetIndex s (I.size a)) :: (b, targetIndex (step s (I.size a)) (I.size b)) ::
      taggedRun I.size (step (step s (I.size a)) (I.size b)) (g ++ c :: r) = _
    have hq₁ : targetIndex s (I.size a) = q := by simp [targetIndex, s, q, h₁]
    have hq₂ : targetIndex (s ++ [I.size a]) (I.size b) = q := by
      simp [targetIndex, s, q, h₂, lastSlot]
    rw [hq₁, hs, hq₂, hss, taggedRun_append]
    rfl
  have hnone : rankFiber q u = [] := List.filterMap_eq_nil_iff.mpr (fun z hz =>
    if_neg (ne_of_lt (taggedRun_index_lt I.size [] l hz)))
  have hex : ∃ w, rankFiber q (taggedRun I.size [] (word I π)) = a :: b :: c :: w := by
    change openingTripleAt q _ = _ at htrip
    unfold openingTripleAt at htrip
    split at htrip
    next a' b' c' w he =>
      have hEq : (a', b', c') = (a, b, c) := Option.some.inj htrip
      cases hEq
      exact ⟨w, he⟩
    next => simp at htrip
  obtain ⟨w, hf⟩ := hex
  have hcount : rankFiber q G ++ rankFiber q ((c, d) :: v) = c :: w := by
    rw [htape] at hf
    unfold rankFiber at hnone hf ⊢
    simp only [List.filterMap_append, hnone, List.nil_append, List.filterMap_cons] at hf
    exact (List.cons.inj (List.cons.inj hf).2).2
  have hnd : (l ++ ([a, b] ++ g ++ [c]) ++ r).Nodup := hw ▸ List.nodup_ofFn_ofInjective π.injective
  have hd' := List.disjoint_of_nodup_append hnd
  have hnBlock : ([a, b] ++ g ++ [c]).Nodup := hnd.of_append_left.of_append_right
  have hcg : c ∉ g := fun hc => (List.disjoint_of_nodup_append hnBlock) (List.mem_append_right _ hc) (by simp)
  have hcr : c ∉ r := fun hc => hd' (List.mem_append_right _ (by simp)) hc
  have hG : rankFiber q G = [] := by
    cases he : rankFiber q G with
    | nil => rfl
    | cons a' t =>
      exfalso
      have hEq : a' = c := (List.cons.inj (by simpa only [he, List.cons_append] using hcount)).1
      have hc : c ∈ rankFiber q G := by simp [he, hEq]
      apply hcg
      simpa only [G, taggedRun_labels] using mem_rankFiber_label q G c hc
  have hg (z) (hz : z ∈ G) : z.2 ≠ q := by
    have he := List.filterMap_eq_nil_iff.mp hG z hz
    intro h
    simp [h] at he
  rw [hG, List.nil_append] at hcount
  have hd : d = q := by
    by_contra he
    have hh : rankFiber q v = c :: w := by simpa [rankFiber, he] using hcount
    have hc : c ∈ rankFiber q v := by simp [hh]
    apply hcr
    simpa only [v, taggedRun_labels] using mem_rankFiber_label q v c hc
  refine ⟨hg, hlen, ?_⟩
  change targetIndex T (I.size c) = q at hd
  have hi : q < T.length := by omega
  cases ht : target T (I.size c) with
  | none => simp [targetIndex, ht] at hd; omega
  | some i =>
    have he : i.val = q := by simpa [targetIndex, ht] using hd
    exact congrArg some (Fin.ext he)

/-- On the exact tape splice of (iv), the singleton coordinate is unchanged
and all opening pairs remain adjacent. The designated triple uses rank `q`
and the old opening pair is its first two labels. -/
theorem postpone_pair_earlier_coordinates {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) (a b c : α) (u g v : List (α × ℕ))
    (hgap : ∀ z ∈ g, z.2 ≠ q)
    (hn : ((u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)).map Prod.fst).Nodup)
    (hpair : openingPairAt q (u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)) = some (a, b))
    (hAdj : ∀ p ∈ openingPairs (u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)),
      Adjacent p.1 p.2 ((u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)).map Prod.fst)) :
    let old := u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)
    let new := u ++ g ++ (a, q) :: (b, q) :: (c, q) :: v
    openingPairs new = openingPairs old ∧
    badSingletonBits (singletonBits new) = badSingletonBits (singletonBits old) ∧
    ∀ p ∈ openingPairs new, Adjacent p.1 p.2 (new.map Prod.fst) := by
  classical
  dsimp only
  let t := u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)
  let mid := u ++ (a, q) :: (g ++ (b, q) :: (c, q) :: v)
  let new := u ++ g ++ (a, q) :: (b, q) :: (c, q) :: v
  have hstep₁ : openingPairs mid = openingPairs t := by
    simpa [mid, t, List.append_assoc] using
      openingPairs_postpone_eq (Equiv.refl ℕ) q b (u ++ [(a, q)]) g ((c, q) :: v) hgap
  have hstep₂ : openingPairs new = openingPairs mid := by
    simpa [new, mid] using openingPairs_postpone_eq (Equiv.refl ℕ) q a u g ((b, q) :: (c, q) :: v) hgap
  have hEq := hstep₂.trans hstep₁
  have hs₁ : badSingletonBits (singletonBits mid) = badSingletonBits (singletonBits t) := by
    simpa [mid, t, List.append_assoc] using singletonBits_postpone_eq (Equiv.refl ℕ) q b c (u ++ [(a, q)]) g v hgap
  have hs₂ : badSingletonBits (singletonBits new) = badSingletonBits (singletonBits mid) := by
    simpa [new, mid] using singletonBits_postpone_eq (Equiv.refl ℕ) q a b u g ((c, q) :: v) hgap
  refine ⟨hEq, hs₂.trans hs₁, ?_⟩
  intro p hp
  change p ∈ openingPairs new at hp
  change Adjacent p.1 p.2 (new.map Prod.fst)
  by_cases he : p = (a, b)
  · subst p
    simp only [new, List.map_append, List.map_cons]
    generalize u.map Prod.fst ++ g.map Prod.fst = w
    induction w with
    | nil => exact .here _
    | cons x w ih => exact .there _ ih
  rw [hEq] at hp
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
  have hk' : k ≠ q := by
    intro h
    subst k
    exact he (Option.some.inj (hk.symm.trans hpair))
  have hp' := openingPair_members hk
  have hab := openingPair_members hpair
  have hc : (c, q) ∈ t := by simp [t]
  have hdis (x y : α) (hx : (x, k) ∈ t) (hy : (y, q) ∈ t) : x ≠ y := by
    intro he
    have hh : (x, k) = (y, q) := List.inj_on_of_nodup_map hn hx hy he
    exact hk' (congrArg Prod.snd hh)
  have hA := hAdj p hp
  simp only [List.map_append, List.map_cons] at hA
  have hA₁ : Adjacent p.1 p.2 ((u.map Prod.fst ++ [a]) ++ b :: (g.map Prod.fst ++ c :: v.map Prod.fst)) := by
    simpa [List.append_assoc] using hA
  have hA₂ := Adjacent.erase_middle (u.map Prod.fst ++ [a]) (g.map Prod.fst ++ c :: v.map Prod.fst)
    (hdis _ _ hp'.1 hab.2) (hdis _ _ hp'.2 hab.2) hA₁
  have hA₃ : Adjacent p.1 p.2 ((u.map Prod.fst ++ [a] ++ g.map Prod.fst) ++ c :: v.map Prod.fst) := by
    simpa only [List.append_assoc] using hA₂
  have hA₄ := Adjacent.insert_before (u.map Prod.fst ++ [a] ++ g.map Prod.fst) (v.map Prod.fst)
    (hdis _ _ hp'.2 hc) hA₃ (x := b)
  have hA₅ : Adjacent p.1 p.2 (u.map Prod.fst ++ a :: (g.map Prod.fst ++ b :: c :: v.map Prod.fst)) := by
    simpa [List.append_assoc] using hA₄
  have hA₆ := Adjacent.erase_middle (u.map Prod.fst) (g.map Prod.fst ++ b :: c :: v.map Prod.fst)
    (hdis _ _ hp'.1 hab.1) (hdis _ _ hp'.2 hab.1) hA₅
  have hA₇ : Adjacent p.1 p.2 ((u.map Prod.fst ++ g.map Prod.fst) ++ b :: c :: v.map Prod.fst) := by
    simpa only [List.append_assoc] using hA₆
  have hA₈ := Adjacent.insert_before (u.map Prod.fst ++ g.map Prod.fst) (c :: v.map Prod.fst)
    (hdis _ _ hp'.2 hab.2) hA₇ (x := a)
  simpa [new] using hA₈

private theorem prior_load_has_receipt (I : Instance) (π : Order I) (l r : List (Label I))
    (hword : word I π = l ++ r) (k : ℕ) (hk : k < (runFrom [] (l.map I.size)).length) :
    0 < rankCount k (taggedRun I.size [] l) := by
  have hstate : stateAfter I π l.length = runFrom [] (l.map I.size) := by
    rw [stateAfter, hword, List.take_append_of_le_length le_rfl, List.take_length]
  by_contra! hn
  have hzero : rankCount k (taggedRun I.size [] l) = 0 := by omega
  have hno (z : Label I × ℕ) (hz : z ∈ taggedRun I.size [] l) : z.2 ≠ k := by
    intro he
    have hp : 0 < (List.map Prod.snd (taggedRun I.size [] l)).count k :=
      List.count_pos_iff.mpr (List.mem_map.mpr ⟨z, hz, he⟩)
    exact (ne_of_gt hp) hzero
  have he := untouched_load I.size [] l k hno
  rw [← hstate] at he hk
  have hp := load_pos_of_lt I π l.length k hk
  change 0 < load (stateAfter I π l.length) k at hp
  rw [he] at hp
  simp [load] at hp

/-- The distinct-row (iv) move preserves the instance, count, singleton
coordinate and opening-pair condition. Its fourth-coordinate potential
strictly drops. The exact trace cut provides the no-opening premises. -/
theorem reorder_opening_triple_fourth_descent (I : Instance) (π : Order I)
    (l g r : List (Label I)) (a b c : Label I) (hne : g ≠ [])
    (hw : word I π = l ++ ([a, b] ++ g ++ [c]) ++ r)
    (ha : I.size a ≤ 1 / 2)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (h₂ : target (runFrom [] (l.map I.size) ++ [I.size a]) (I.size b) =
      some (lastSlot (runFrom [] (l.map I.size)) (I.size a)))
    (htrip : openingTripleAt (runFrom [] (l.map I.size)).length (taggedRun I.size [] (word I π)) = some (a, b, c))
    (hbefore : (stateAfter I π (l.length + 2 + g.length)).length = (runFrom [] (l.map I.size)).length + 1)
    (hAdj : ∀ p ∈ openingPairs (taggedRun I.size [] (word I π)), Adjacent p.1 p.2 (word I π)) :
    ∃ σ : Order I, word I σ = l ++ g ++ a :: b :: c :: r ∧ bins I σ = bins I π ∧
      singletonViolations I σ = singletonViolations I π ∧
      openingPairs (taggedRun I.size [] (word I σ)) = openingPairs (taggedRun I.size [] (word I π)) ∧
      (∀ p ∈ openingPairs (taggedRun I.size [] (word I σ)), Adjacent p.1 p.2 (word I σ)) ∧
      openingTripleGapDefect I σ < openingTripleGapDefect I π := by
  let s := runFrom [] (l.map I.size)
  let T := runFrom (s ++ [I.size a + I.size b]) (g.map I.size)
  let q := s.length
  let u := taggedRun I.size [] l
  let G := taggedRun I.size (s ++ [I.size a + I.size b]) g
  let v := taggedRun I.size (step T (I.size c)) r
  obtain ⟨hg, hl, ht⟩ := fourth_gap_premises I π l g r a b c hw h₁ h₂ htrip hbefore
  change T.length = q + 1 at hl
  let i : Fin T.length := ⟨q, by omega⟩
  change target T (I.size c) = some i at ht
  have ht' : targetIndex T (I.size c) = q := by simp [targetIndex, ht, i]
  obtain ⟨hnewT, holdT, hcount⟩ := postpone_pair_tagged_splice I.size s a b g (c :: r) ha
    (fun x _ => (I.size_pos x).le) h₁ h₂ hg hl
  have hv : taggedRun I.size T (c :: r) = (c, q) :: v := by
    change (c, targetIndex T (I.size c)) :: v = _
    rw [ht']
  rw [hv] at hnewT holdT
  let w := l ++ g ++ a :: b :: c :: r
  have hw₀ : word I π = l ++ a :: b :: (g ++ c :: r) := by simp [hw, List.append_assoc]
  have hperm : w.Perm (word I π) := by
    rw [hw₀]
    have hh := (List.perm_append_comm (l₁ := g) (l₂ := [a, b])).append_left l |>.append_right (c :: r)
    simpa [w, List.append_assoc] using hh
  obtain ⟨σ, hσ⟩ := exists_order_of_word_perm I π w hperm
  have ho : taggedRun I.size [] (word I π) = u ++ (a, q) :: (b, q) :: (G ++ (c, q) :: v) := by
    rw [hw₀, taggedRun_append]
    exact congrArg (fun t => u ++ t) holdT
  have hw' : w = l ++ (g ++ a :: b :: c :: r) := by simp [w, List.append_assoc]
  have hnew : taggedRun I.size [] (word I σ) = u ++ G ++ (a, q) :: (b, q) :: (c, q) :: v := by
    rw [hσ, hw', taggedRun_append, List.append_assoc]
    exact congrArg (fun t => u ++ t) hnewT
  have hc : bins I σ = bins I π := by
    have htake (τ : Order I) : (word I τ).take I.n = word I τ := List.take_of_length_le (by simp [word])
    rw [bins, bins, stateAfter, stateAfter, htake, htake, hσ, hw', hw₀]
    simp only [List.map_append, runFrom_append]
    simpa only [List.map_append, runFrom_append] using congrArg List.length hcount
  have hpair : openingPairAt q (taggedRun I.size [] (word I π)) = some (a, b) := by
    change openingTripleAt q (taggedRun I.size [] (word I π)) = some (a, b, c) at htrip
    unfold openingTripleAt at htrip
    unfold openingPairAt
    split at htrip
    next x y z t hEq =>
      have he : (x, y, z) = (a, b, c) := Option.some.inj htrip
      cases he
      simp [hEq]
    next => simp at htrip
  have hnd : ((u ++ (a, q) :: (b, q) :: (G ++ (c, q) :: v)).map Prod.fst).Nodup := by
    rw [← ho, taggedRun_labels]
    exact List.nodup_ofFn_ofInjective π.injective
  have hAdj' : ∀ p ∈ openingPairs (u ++ (a, q) :: (b, q) :: (G ++ (c, q) :: v)),
      Adjacent p.1 p.2 ((u ++ (a, q) :: (b, q) :: (G ++ (c, q) :: v)).map Prod.fst) := by
    rw [← ho, taggedRun_labels]
    exact hAdj
  have hbefore (k : ℕ) (hk : 0 < rankCount k G) : 0 < rankCount k u := by
    have hm : k ∈ G.map Prod.snd := List.count_pos_iff.mp hk
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp hm
    have hh : z.2 < T.length := taggedRun_index_lt I.size (s ++ [I.size a + I.size b]) g hz
    have hn := hg z hz
    change z.2 ≠ q at hn
    have hlen : T.length = q + 1 := hl
    have hlt : k < q := by omega
    exact prior_load_has_receipt I π l (a :: b :: (g ++ c :: r)) (by rw [hw]; simp [List.append_assoc]) k hlt
  have hprior (k : ℕ) (_hk : k < bins I π) (hne' : k ≠ q) : 2 ≤ rankCount k u ∨ rankCount k G = 0 :=
    gap_prior_counts_of_opening_adjacency q k a b u G ((c, q) :: v) hne' (hbefore k) hnd hAdj'
  have hGne : G ≠ [] := by
    intro hnil
    apply hne
    have he := taggedRun_labels I.size (s ++ [I.size a + I.size b]) g
    change G.map Prod.fst = g at he
    simpa [hnil] using he.symm
  have hq : q < bins I π := by
    have hm : (a, q) ∈ taggedRun I.size [] (word I π) := by rw [ho]; simp
    have hh := taggedRun_index_lt I.size [] (word I π) hm
    have ht := List.take_of_length_le (by simp [word] : (word I π).length ≤ I.n)
    simpa only [bins, stateAfter, ht] using hh
  have hU (z) (hz : z ∈ u) : z.2 ≠ q := ne_of_lt (taggedRun_index_lt I.size [] l hz)
  obtain ⟨hP, hS, hA⟩ := postpone_pair_earlier_coordinates q a b c u G v hg hnd (ho ▸ hpair) hAdj'
  have hD := tripleGapDefect_pair_move_lt (bins I π) q u G v a b c hq hU hg hGne hprior
  refine ⟨σ, hσ, hc, ?_, ?_, ?_, ?_⟩
  · simpa only [singletonViolations, hnew, ho] using hS
  · simpa only [hnew, ho] using hP
  · rw [hnew]; simpa only [← hnew, taggedRun_labels] using hA
  · simpa only [openingTripleGapDefect, hc, hnew, ho] using hD

end BFAbsolute.DosaSgall
