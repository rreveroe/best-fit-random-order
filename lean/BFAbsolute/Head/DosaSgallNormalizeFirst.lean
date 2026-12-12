import BFAbsolute.Head.DosaSgallNormalize

/-! Appendix C, Lemma 4.1(i), for the actual first-maximizer Best Fit. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

private theorem taggedRun_append {α : Type*} (size : α → ℝ) (s : State) (u v : List α) :
    taggedRun size s (u ++ v) = taggedRun size s u ++ taggedRun size (runFrom s (u.map size)) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [taggedRun, runFrom, ih]

@[simp] private theorem taggedRun_map_fst {α : Type*} (size : α → ℝ) (s : State) (w : List α) :
    (taggedRun size s w).map Prod.fst = w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp [taggedRun, ih]

/-- Moving the sole receipt of an actual singleton bin to the end preserves
all surviving receipt groups, with opening-order ranks compressed, and opens
one new last bin. No load-tie hypothesis is required. -/
theorem singleton_to_end_replay (I : Instance) (π : Order I) (r : Fin (bins I π))
    (j : Fin I.n) (hs : receipts I π r.val I.n = {j}) :
    let w := dropFiberKeepLast I π r j
    (runFrom [] (w.map I.size)).length = bins I π ∧
    taggedRun I.size [] w =
      survivingTags r.val (taggedRun I.size [] (word I π)) ++ [(π j, bins I π - 1)] := by
  have hmem : j ∈ receipts I π r.val I.n := by simp [hs]
  have hj : destAt I π j = r.val := (mem_receipts.mp hmem).2.symm
  have href : ∀ b : Fin (bins I π), b ≠ r → 1 < bfLoad I π b + I.size (π j) := by
    intro b hb
    linarith [other_bfLoad_of_singleton I π r b j hs hb]
  have ht : target ((stateAfter I π I.n).eraseIdx r.val) (I.size (π j)) = none := by
    apply target_none_eraseIdx_of_survivor_refusal
    intro b hb
    have h := href b (fun h => hb (congrArg Fin.val h))
    change 1 < load (stateAfter I π I.n) b.val + I.size (π j) at h
    rwa [load_eq_get] at h
  refine ⟨dropFiberKeepLast_count I π r j href, ?_⟩
  rw [dropFiberKeepLast, taggedRun_append, (replay_after_erase_finalFiber I π r).1,
    (replay_after_erase_finalFiber I π r).2, taggedRun_word]
  have hr : r.val < (stateAfter I π I.n).length := r.isLt
  simp [taggedRun, targetIndex, ht, List.length_eraseIdx, hr, bins]

/-- The second coordinate of the paper's measure, calculated from the actual
trace. Each `true` before some `false` contributes exactly one. -/
def badSingletonBits : List Bool → ℕ
  | [] => 0
  | b :: l => badSingletonBits l + if b = true ∧ false ∈ l then 1 else 0

/-- Mark each receipt whose bin has exactly one receipt on the complete tape. -/
def singletonBits {α : Type*} (t : List (α × ℕ)) : List Bool :=
  t.map (fun a => decide ((t.map Prod.snd).count a.2 = 1))

noncomputable def singletonViolations (I : Instance) (π : Order I) : ℕ :=
  badSingletonBits (singletonBits (taggedRun I.size [] (word I π)))

private theorem badSingletonBits_move (u v : List Bool) (h : false ∈ v) :
    badSingletonBits (u ++ true :: v) = badSingletonBits (u ++ v ++ [true]) + 1 := by
  have happ (l : List Bool) : badSingletonBits (l ++ [true]) = badSingletonBits l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [badSingletonBits, ih]
  rw [happ]
  induction u with
  | nil => simp [badSingletonBits, h]
  | cons b u ih =>
    have hv : false ∈ u ++ v := List.mem_append_right _ h
    have hv' : false ∈ u ++ true :: v := List.mem_append_right _ (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, badSingletonBits, hv, hv', and_true, ih]
    omega

private theorem singletonBits_map_rank {α : Type*} (t : List (α × ℕ)) (f : ℕ → ℕ)
    (hf : ∀ a ∈ t, ∀ b ∈ t, f a.2 = f b.2 → a.2 = b.2) :
    singletonBits (t.map (fun a => (a.1, f a.2))) = singletonBits t := by
  simp only [singletonBits, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro a ha
  have h : (List.map (fun b : α × ℕ => f b.2) t).count (f a.2) = (t.map Prod.snd).count a.2 := by
    simp only [List.count_eq_countP, List.countP_map, Function.comp_def]
    apply List.countP_congr
    intro b hb
    simp only [beq_iff_eq]
    exact ⟨hf b hb a ha, congrArg f⟩
  simp [h]

private theorem singletonBits_perm_move {α : Type*} (u v : List (α × ℕ)) (a : α × ℕ) :
    singletonBits (u ++ v ++ [a]) =
      let f := fun b : α × ℕ => decide (((u ++ a :: v).map Prod.snd).count b.2 = 1)
      u.map f ++ v.map f ++ [f a] := by
  have hp : (u ++ v ++ [a]).Perm (u ++ a :: v) := by
    rw [List.append_assoc]
    exact (List.perm_append_comm (l₁ := v) (l₂ := [a])).append_left u
  have he : (fun b : α × ℕ => decide (((u ++ v ++ [a]).map Prod.snd).count b.2 = 1)) =
      (fun b : α × ℕ => decide (((u ++ a :: v).map Prod.snd).count b.2 = 1)) := by
    funext b
    rw [List.perm_iff_count.mp (hp.map Prod.snd) b.2]
  unfold singletonBits
  rw [he]
  simp only [List.map_append, List.map_singleton]

private def lastRank (r n i : ℕ) : ℕ := if i = r then n - 1 else eraseRank r i

private theorem lastRank_inj {r n i k : ℕ} (hr : r < n) (hi : i < n) (hk : k < n)
    (h : lastRank r n i = lastRank r n k) : i = k := by
  unfold lastRank eraseRank at h
  split at h <;> split at h <;> repeat' first | split at h | omega

private theorem survivingTags_eq_map {α : Type*} (t : List (α × ℕ)) (r n : ℕ)
    (h : ∀ a ∈ t, a.2 ≠ r) :
    survivingTags r t = t.map (fun a => (a.1, lastRank r n a.2)) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases a with ⟨a, i⟩
    change i ≠ r at ha
    simpa [survivingTags, ha, lastRank] using congrArg (List.cons (a, eraseRank r i)) ht

private theorem singletonBits_relocate {α : Type*} (u v : List (α × ℕ)) (a : α × ℕ) (n : ℕ)
    (hr : a.2 < n) (hbound : ∀ b ∈ u ++ a :: v, b.2 < n)
    (hu : ∀ b ∈ u, b.2 ≠ a.2) (hv : ∀ b ∈ v, b.2 ≠ a.2) :
    singletonBits (survivingTags a.2 (u ++ a :: v) ++ [(a.1, n - 1)]) =
      let f := fun b : α × ℕ => decide (((u ++ a :: v).map Prod.snd).count b.2 = 1)
      u.map f ++ v.map f ++ [f a] := by
  let F := fun b : α × ℕ => (b.1, lastRank a.2 n b.2)
  have he : survivingTags a.2 (u ++ a :: v) ++ [(a.1, n - 1)] = (u ++ v ++ [a]).map F := by
    change List.filterMap _ (u ++ a :: v) ++ _ = _
    rw [List.filterMap_append]
    change survivingTags a.2 u ++ survivingTags a.2 (a :: v) ++ _ = _
    have hskip : survivingTags a.2 (a :: v) = survivingTags a.2 v := by simp [survivingTags]
    rw [hskip, survivingTags_eq_map u _ n hu, survivingTags_eq_map v _ n hv]
    simp [F, lastRank]
  rw [he, singletonBits_map_rank]
  · exact singletonBits_perm_move u v a
  · intro b hb c hc h
    have hb' : b ∈ u ++ a :: v := by simpa [or_left_comm, or_comm, or_assoc] using hb
    have hc' : c ∈ u ++ a :: v := by simpa [or_left_comm, or_comm, or_assoc] using hc
    exact lastRank_inj hr (hbound b hb') (hbound c hc') h

private theorem count_rank_eq_card_receipts (I : Instance) (π : Order I) (r : ℕ) :
    ((taggedRun I.size [] (word I π)).map Prod.snd).count r =
      (receipts I π r I.n).card := by
  classical
  have he : (taggedRun I.size [] (word I π)).map Prod.snd =
      (List.finRange I.n).map (destAt I π) := by
    rw [taggedRun_word]
    simp [List.finRange, List.map_ofFn, Function.comp_def]
  let p : Fin I.n → Bool := fun j => decide (destAt I π j = r)
  let l := (List.finRange I.n).filter p
  have hl : l.toFinset = receipts I π r I.n := by
    ext j
    simp [l, p, mem_receipts, j.isLt, eq_comm]
  have hn : l.Nodup := (List.nodup_finRange _).filter _
  rw [he, List.count_eq_length_filter, List.filter_map, List.length_map,
    ← hl, List.toFinset_card_of_nodup hn]
  simp [l, p, Function.comp_def, Bool.beq_eq_decide_eq]

private theorem word_of_perm (I : Instance) (π : Order I) (w : List (Label I))
    (h : w.Perm (word I π)) : ∃ σ : Order I, word I σ = w := by
  have hn : w.length = I.n := h.length_eq.trans (by simp [word])
  have hw : w.Nodup := h.nodup_iff.mpr (List.nodup_ofFn_ofInjective π.injective)
  let e := Equiv.ofBijective w.get ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨List.nodup_iff_injective_get.mp hw, by simpa using hn⟩)
  let σ : Order I := (finCongr hn.symm).trans e
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simpa [word] using hn.symm
  · intro n h₁ h₂
    simp [word, σ, e, List.get_eq_getElem]

private theorem tape_rank_lt (I : Instance) (π : Order I) {a : Label I × ℕ}
    (ha : a ∈ taggedRun I.size [] (word I π)) : a.2 < bins I π := by
  rw [taggedRun_word, List.mem_ofFn] at ha
  obtain ⟨j, rfl⟩ := ha
  exact (destAt_lt I π j).trans_le (length_mono_between I π (by omega) le_rfl)

private theorem badSingletonBits_split {l : List Bool} (h : 0 < badSingletonBits l) :
    ∃ u v, l = u ++ true :: v ∧ false ∈ v := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases hb : b = true ∧ false ∈ l
    · exact ⟨[], l, by simp [hb.1], hb.2⟩
    · have hl : 0 < badSingletonBits l := by simpa [badSingletonBits, hb] using h
      obtain ⟨u, v, he, hv⟩ := ih hl
      exact ⟨b :: u, v, congrArg (List.cons b) he, hv⟩

/-- The reordering for Lemma 4.1(i) on the same instance. It preserves all
sizes and all offline assignments literally. The first lexicographic
coordinate is unchanged and the second decreases by exactly one. -/
theorem normalize_singleton_suffix_step (I : Instance) (π : Order I)
    (h : 0 < singletonViolations I π) :
    ∃ σ : Order I, bins I σ = bins I π ∧
      singletonViolations I σ + 1 = singletonViolations I π := by
  let t := taggedRun I.size [] (word I π)
  let f : Label I × ℕ → Bool := fun a => decide ((t.map Prod.snd).count a.2 = 1)
  obtain ⟨x, y, hxy, hy⟩ := badSingletonBits_split h
  change t.map f = x ++ true :: y at hxy
  obtain ⟨u, w, ht, hu, hw⟩ := List.map_eq_append_iff.mp hxy
  obtain ⟨a, v, rfl, hfa, hv⟩ := List.map_eq_cons_iff.mp hw
  have ha : a ∈ t := by rw [ht]; simp
  let r : Fin (bins I π) := ⟨a.2, tape_rank_lt I π ha⟩
  have hj : ∃ j, (π j, destAt I π j) = a := by
    simpa only [t, taggedRun_word, List.mem_ofFn] using ha
  obtain ⟨j, hj⟩ := hj
  have hjr : destAt I π j = r.val := congrArg Prod.snd hj
  have hja : π j = a.1 := congrArg Prod.fst hj
  have hcount : (t.map Prod.snd).count a.2 = 1 := of_decide_eq_true hfa
  have hs : receipts I π r.val I.n = {j} := by
    have hc : (receipts I π r.val I.n).card = 1 :=
      (count_rank_eq_card_receipts I π r.val).symm.trans hcount
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
    have hjm : j ∈ receipts I π r.val I.n := mem_receipts.mpr ⟨j.isLt, hjr.symm⟩
    have hjk : j = k := Finset.mem_singleton.mp (hk ▸ hjm)
    rw [hk, hjk]
  have hzero (l : List (Label I × ℕ)) (hl : (l.map Prod.snd).count a.2 = 0) :
      ∀ b ∈ l, b.2 ≠ a.2 := by
    intro b hb he
    exact (List.count_eq_zero.mp hl) (List.mem_map.mpr ⟨b, hb, he⟩)
  have hcounts := hcount
  rw [ht] at hcounts
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, beq_self_eq_true,
    if_true] at hcounts
  have hun := hzero u (by omega)
  have hvn := hzero v (by omega)
  obtain ⟨hb, htags⟩ := singleton_to_end_replay I π r j hs
  let w := dropFiberKeepLast I π r j
  change taggedRun I.size [] w = survivingTags r.val t ++ [(π j, bins I π - 1)] at htags
  have hperm : w.Perm (word I π) := by
    have hsv : survivingTags r.val t = survivingTags r.val u ++ survivingTags r.val v := by
      rw [ht]
      change List.filterMap _ (u ++ a :: v) = _
      rw [List.filterMap_append]
      rcases a with ⟨aa, rr⟩
      simp [survivingTags, r]
    rw [hsv, survivingTags_eq_map u _ (bins I π) hun,
      survivingTags_eq_map v _ (bins I π) hvn] at htags
    have hfst := congrArg (List.map Prod.fst) htags
    have hfsto := congrArg (List.map Prod.fst) ht
    simp only [t, taggedRun_map_fst, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil] at hfst hfsto
    rw [hfst, hfsto, hja, List.append_assoc]
    exact (List.perm_append_comm (l₁ := v.map Prod.fst) (l₂ := [a.1])).append_left _
  obtain ⟨σ, hσ⟩ := word_of_perm I π w hperm
  have hb' : bins I σ = bins I π := by
    have htaken : (word I σ).take I.n = word I σ := List.take_of_length_le (by simp [word])
    change (runFrom [] (((word I σ).take I.n).map I.size)).length = bins I π
    rw [htaken, hσ]
    exact hb
  refine ⟨σ, hb', ?_⟩
  have hbits : singletonBits (taggedRun I.size [] w) = x ++ y ++ [true] := by
    have hbound : ∀ b ∈ u ++ a :: v, b.2 < bins I π := by
      intro b h
      have h' : b ∈ t := ht.symm ▸ h
      exact tape_rank_lt I π h'
    have hm := singletonBits_relocate u v a (bins I π) r.isLt hbound hun hvn
    rw [← ht] at hm
    change singletonBits (survivingTags r.val t ++ [(a.1, bins I π - 1)]) =
      u.map f ++ v.map f ++ [f a] at hm
    rw [htags, hja, hm, hu, hv, hfa]
  change badSingletonBits (singletonBits (taggedRun I.size [] (word I σ))) + 1 = _
  rw [hσ, hbits, ← badSingletonBits_move x y hy]
  exact congrArg badSingletonBits hxy.symm

/-- Condition (i): once a singleton receipt arrives, all later receipts are
also from singleton bins. The fibers are those of the completed BF run. -/
def SingletonSuffix (I : Instance) (π : Order I) : Prop :=
  ∀ j k : Fin I.n, j < k → (receipts I π (destAt I π j) I.n).card = 1 →
    (receipts I π (destAt I π k) I.n).card = 1

private theorem badSingletonBits_eq_zero_iff (l : List Bool) :
    badSingletonBits l = 0 ↔ l.Pairwise (fun a b => a = true → b = true) := by
  induction l with
  | nil => simp [badSingletonBits]
  | cons b l ih =>
    cases b with
    | false => simp [badSingletonBits, ih]
    | true => simp [badSingletonBits, ih, and_comm]

theorem singletonViolations_eq_zero_iff (I : Instance) (π : Order I) :
    singletonViolations I π = 0 ↔ SingletonSuffix I π := by
  let f (j : Fin I.n) := decide ((receipts I π (destAt I π j) I.n).card = 1)
  have hb : singletonBits (taggedRun I.size [] (word I π)) = List.ofFn f := by
    calc
      _ = (taggedRun I.size [] (word I π)).map
          (fun a => decide ((receipts I π a.2 I.n).card = 1)) := by
        simp only [singletonBits, count_rank_eq_card_receipts]
      _ = _ := by simp [taggedRun_word, List.map_ofFn, Function.comp_def, f]
  rw [singletonViolations, hb, badSingletonBits_eq_zero_iff, List.pairwise_iff_getElem]
  constructor
  · intro h j k hjk hj
    have h₁ : j.val < (List.ofFn f).length := by simp [j.isLt]
    have h₂ : k.val < (List.ofFn f).length := by simp [k.isLt]
    have h' := h j.val k.val h₁ h₂ hjk
    simpa [f, hj] using h'
  · intro h j k hj hk hjk
    have hj' : j < I.n := by simpa using hj
    have hk' : k < I.n := by simpa using hk
    simpa [f] using h ⟨j, hj'⟩ ⟨k, hk'⟩ hjk

/-- Condition (i) can be attained on the same sized, labelled instance,
without changing the actual BF count or any offline row. -/
theorem exists_order_singleton_suffix (I : Instance) (π : Order I) :
    ∃ σ : Order I, bins I σ = bins I π ∧ SingletonSuffix I σ := by
  classical
  let P (m : ℕ) := ∃ σ : Order I, bins I σ = bins I π ∧ singletonViolations I σ = m
  have hex : ∃ m, P m := ⟨_, π, rfl, rfl⟩
  obtain ⟨σ, hb, hm⟩ := Nat.find_spec hex
  refine ⟨σ, hb, (singletonViolations_eq_zero_iff I σ).mp ?_⟩
  by_contra hne
  obtain ⟨τ, ht, hdec⟩ := normalize_singleton_suffix_step I σ (Nat.pos_of_ne_zero hne)
  have hle := Nat.find_min' hex (show P (singletonViolations I τ) from ⟨τ, ht.trans hb, rfl⟩)
  omega

/-- On the frozen rational violating premise, the one-step comparison is
strict in the first two lexicographic coordinates; all later coordinates
are irrelevant. The optimum, original labels, and rational sizes are fixed. -/
theorem normalize_singleton_suffix_violation (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (h : ¬ SingletonSuffix I π) :
    ∃ σ : Order I, (∀ a, ∃ q : ℚ, I.size a = q) ∧ bins I σ = bins I π ∧
      (¬ bins I σ ≤ (17 * opt I) / 10) ∧
      Prod.Lex (· < ·) (· < ·) (I.n, singletonViolations I σ) (I.n, singletonViolations I π) := by
  have hp : 0 < singletonViolations I π := Nat.pos_of_ne_zero
    (fun hz => h ((singletonViolations_eq_zero_iff I π).mp hz))
  obtain ⟨σ, hb, hdec⟩ := normalize_singleton_suffix_step I π hp
  refine ⟨σ, hrat, hb, by rwa [hb], Prod.Lex.right _ ?_⟩
  omega

/-- Lemma 4.1(i) alone, specialized to the frozen rational violating premise. -/
theorem exists_violation_normalized_i
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      (¬ bins I π ≤ (17 * opt I) / 10) ∧ SingletonSuffix I π := by
  obtain ⟨I, π, hr, hv⟩ := hex
  obtain ⟨σ, hb, hs⟩ := exists_order_singleton_suffix I π
  exact ⟨I, σ, hr, by rwa [hb], hs⟩

end BFAbsolute.DosaSgall
