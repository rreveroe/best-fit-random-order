import BFAbsolute.Head.DosaSgallNormalize
import Mathlib.Order.WellFounded

/-! Strict item-count reductions for already adjacent receipts in Appendix C,
Lemma 4.1(iii) and (iv). The reordering that makes those receipts adjacent is
not assumed to preserve labelled ties. -/

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- Merge `drop` into the representative `keep`. -/
noncomputable def mergedSize (I : Instance) (keep drop : Label I) (a : Label I) : ℝ :=
  if a = keep then I.size keep + I.size drop else I.size a

/-- The transformed ordered word has one label per surviving representative. -/
noncomputable def mergedWordInstance (I : Instance) (w : List (Label I)) (hw : 0 < w.length)
    (keep drop : Label I) (hfit : I.size keep + I.size drop ≤ 1) : Instance where
  n := w.length
  n_pos := hw
  size := fun j => mergedSize I keep drop (w.get j)
  size_pos := fun j => by
    unfold mergedSize
    split
    · exact add_pos (I.size_pos _) (I.size_pos _)
    · exact I.size_pos _
  size_le_one := fun j => by
    unfold mergedSize
    split
    · exact hfit
    · exact I.size_le_one _

private theorem bins_mergedWordInstance (I : Instance) (w : List (Label I)) (hw : 0 < w.length)
    (a b : Label I) (hf : I.size a + I.size b ≤ 1) :
    bins (mergedWordInstance I w hw a b hf) (Equiv.refl _) =
      (runFrom [] (w.map (mergedSize I a b))).length := by
  let u := List.ofFn (fun j : Fin w.length => j)
  have ht : u.take w.length = u := List.take_of_length_le (by simp [u])
  have hu : u.map w.get = w := by
    simpa only [u, List.map_ofFn, Function.comp_def] using List.ofFn_get w
  change (runFrom [] ((u.take w.length).map (fun j => mergedSize I a b (w.get j)))).length = _
  rw [ht]
  calc
    _ = (runFrom [] ((u.map w.get).map (mergedSize I a b))).length := by
      simp only [List.map_map, Function.comp_def]
    _ = _ := by rw [hu]

/-- The old assignment remains feasible when the merged labels use the same
row. The deleted label is counted only in the representative's merged size. -/
theorem feasible_mergedWordInstance (I : Instance) (w : List (Label I)) (hw : 0 < w.length)
    (hnd : w.Nodup) (a b : Label I) (hn : b ∉ w) (hf : I.size a + I.size b ≤ 1)
    {k : ℕ} (p : Label I → Fin k) (hp : ∀ m, rowLoad I p m ≤ 1) (he : p a = p b) :
    Feasible (mergedWordInstance I w hw a b hf) k := by
  classical
  let e : Fin w.length ↪ Label I := ⟨w.get, List.nodup_iff_injective_get.mp hnd⟩
  refine ⟨fun j => p (e j), fun m => ?_⟩
  let T : Finset (Label I) := (Finset.univ.filter fun j : Fin w.length => p (e j) = m).map e
  let U : Finset (Label I) := Finset.univ.filter fun j => p j = m
  have hsub : T ⊆ U := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have hb : b ∉ T := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact hn (hi ▸ List.get_mem w i)
  have hrow : rowLoad (mergedWordInstance I w hw a b hf) (fun j => p (e j)) m =
      ∑ j ∈ T, mergedSize I a b j := by
    rw [Finset.sum_map]
    rfl
  rw [hrow]
  have hcap : (∑ j ∈ U, I.size j) ≤ 1 := hp m
  by_cases ha : a ∈ T
  · have hbU : b ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, he.symm.trans (Finset.mem_filter.mp (hsub ha)).2⟩
    have hsub' : insert b T ⊆ U := Finset.insert_subset_iff.mpr ⟨hbU, hsub⟩
    have h := (Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub'
      (fun j _ _ => (I.size_pos j).le)).trans hcap
    rw [Finset.sum_insert hb] at h
    have hsum : (∑ j ∈ T, mergedSize I a b j) = (∑ j ∈ T, I.size j) + I.size b := by
      have heq (j : Label I) : mergedSize I a b j = I.size j + if j = a then I.size b else 0 := by
        by_cases hj : j = a <;> simp [mergedSize, hj]
      simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos ha]
    rw [hsum, add_comm]
    exact h
  · have hl : (∑ j ∈ T, mergedSize I a b j) = ∑ j ∈ T, I.size j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn' : j ≠ a := fun h => ha (h ▸ hj)
      simp [mergedSize, hn']
    rw [hl]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (I.size_pos j).le)).trans hcap

/-- The index of the freshly appended bin. -/
def lastSlot (s : State) (x : ℝ) : Fin (s ++ [x]).length := ⟨s.length, by simp⟩

private theorem get_lastSlot (s : State) (x : ℝ) : (s ++ [x]).get (lastSlot s x) = x := by
  simp [lastSlot, List.get_eq_getElem, List.getElem_append_right]

private theorem push_lastSlot (s : State) (x y : ℝ)
    (h : target (s ++ [x]) y = some (lastSlot s x)) : step (s ++ [x]) y = s ++ [x + y] := by
  simp only [step, h]
  rw [get_lastSlot]
  simp [lastSlot, List.set_append_right]

/-- The post-pair state is exactly the state after one merged arrival. -/
theorem merge_opening_pair (s : State) (x y : ℝ) (hy : 0 ≤ y)
    (h₁ : target s x = none) (h₂ : target (s ++ [x]) y = some (lastSlot s x)) :
    runFrom s [x, y] = runFrom s [x + y] := by
  have hm : target s (x + y) = none := (target_eq_none_iff _ _).mpr (fun i => by
    have h := (target_eq_none_iff _ _).mp h₁ i
    linarith)
  change step (step s x) y = step s (x + y)
  have hstep : step s x = s ++ [x] := by simp [step, h₁]
  rw [hstep, push_lastSlot s x y h₂]
  simp [step, hm]

private theorem target_lastSlot_of_refusals (s : State) (x y : ℝ)
    (h : target s y = none) (hfit : x + y ≤ 1) :
    target (s ++ [x]) y = some (lastSlot s x) := by
  have hl (i : Fin (s ++ [x]).length) (hf : (s ++ [x]).get i + y ≤ 1) : i = lastSlot s x := by
    by_contra hn
    have hi := i.isLt
    simp only [List.length_append, List.length_singleton] at hi
    have hlt : i.val < s.length := by
      have hne : i.val ≠ s.length := fun he => hn (Fin.ext he)
      omega
    have hs := (target_eq_none_iff _ _).mp h ⟨i.val, hlt⟩
    simp only [List.get_eq_getElem, List.getElem_append_left hlt] at hf hs
    linarith
  apply (target_eq_some_iff _ _ _).mpr
  refine ⟨by rwa [get_lastSlot], ?_, ?_⟩
  · intro i hi
    rw [hl i hi]
  · intro i hi _
    rw [hl i hi]

/-- Second receipt of a non-huge opener also rejects the old bins. -/
theorem second_opening_refuses (s : State) (x y : ℝ) (hx : x ≤ 1 / 2)
    (h₁ : target s x = none) (h₂ : target (s ++ [x]) y = some (lastSlot s x)) :
    target s y = none := by
  apply (target_eq_none_iff _ _).mpr
  intro i
  by_contra! hf
  let k : Fin (s ++ [x]).length := ⟨i.val, by simp; omega⟩
  have hk : (s ++ [x]).get k = s.get i := by
    simp [List.get_eq_getElem, k, List.getElem_append_left i.isLt]
  have hmax := ((target_eq_some_iff _ _ _).mp h₂).2.1 k (hk.symm ▸ hf)
  rw [hk, get_lastSlot] at hmax
  have hr := (target_eq_none_iff _ _).mp h₁ i
  linarith

/-- Third receipt merges into the second: no bin choice changes after the
adjacent opening block. -/
theorem merge_opening_triple_second (s : State) (x y z : ℝ) (hx : x ≤ 1 / 2) (hz : 0 ≤ z)
    (h₁ : target s x = none) (h₂ : target (s ++ [x]) y = some (lastSlot s x))
    (h₃ : target (s ++ [x + y]) z = some (lastSlot s (x + y))) :
    runFrom s [x, y, z] = runFrom s [x, y + z] := by
  have hY := second_opening_refuses s x y hx h₁ h₂
  have hYZ : target s (y + z) = none := (target_eq_none_iff _ _).mpr (fun i => by
    have h := (target_eq_none_iff _ _).mp hY i
    linarith)
  have hfit := ((target_eq_some_iff _ _ _).mp h₃).1
  rw [get_lastSlot] at hfit
  have ht := target_lastSlot_of_refusals s x (y + z) hYZ (by linarith)
  change step (step (step s x) y) z = step (step s x) (y + z)
  have hsx : step s x = s ++ [x] := by simp [step, h₁]
  rw [hsx, push_lastSlot s x y h₂, push_lastSlot _ _ _ h₃, push_lastSlot _ _ _ ht, add_assoc]

/-- Third receipt merges into the opener. The two remaining arrivals each
reject the old bins, so their order does not affect the post-block state. -/
theorem merge_opening_triple_first (s : State) (x y z : ℝ) (hx : x ≤ 1 / 2) (hz : 0 ≤ z)
    (h₁ : target s x = none) (h₂ : target (s ++ [x]) y = some (lastSlot s x))
    (h₃ : target (s ++ [x + y]) z = some (lastSlot s (x + y))) :
    runFrom s [x, y, z] = runFrom s [x + z, y] := by
  have hY := second_opening_refuses s x y hx h₁ h₂
  have hXZ : target s (x + z) = none := (target_eq_none_iff _ _).mpr (fun i => by
    have h := (target_eq_none_iff _ _).mp h₁ i
    linarith)
  have hfit := ((target_eq_some_iff _ _ _).mp h₃).1
  rw [get_lastSlot] at hfit
  have ht := target_lastSlot_of_refusals s (x + z) y hY (by linarith)
  change step (step (step s x) y) z = step (step s (x + z)) y
  have hsx : step s x = s ++ [x] := by simp [step, h₁]
  have hsxz : step s (x + z) = s ++ [x + z] := by simp [step, hXZ]
  rw [hsx, hsxz, push_lastSlot s x y h₂, push_lastSlot _ _ _ h₃, push_lastSlot _ _ _ ht]
  congr 2
  ring

theorem map_mergedSize_of_absent (I : Instance) (a b : Label I) (l : List (Label I))
    (ha : a ∉ l) : l.map (mergedSize I a b) = l.map I.size := by
  apply List.map_congr_left
  intro j hj
  have hn : j ≠ a := fun he => ha (he ▸ hj)
  simp [mergedSize, hn]

theorem merge_block_perm_violation (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (p : Label I → Fin (opt I)) (hp : ∀ m, rowLoad I p m ≤ 1)
    (l M N r : List (Label I)) (a b : Label I)
    (hw : word I π = l ++ M ++ r) (hsub : ∃ P, P.Sublist M ∧ N.Perm P)
    (hlt : N.length < M.length)
    (hpos : 0 < N.length) (ha : a ∈ M) (hb : b ∈ M) (hbn : b ∉ N)
    (he : p a = p b) (hfit : I.size a + I.size b ≤ 1)
    (hrun : (runFrom (runFrom [] (l.map I.size)) (N.map (mergedSize I a b))).Perm
      (runFrom (runFrom [] (l.map I.size)) (M.map I.size))) :
    ∃ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) ∧
      bins J σ = bins I π ∧ Feasible J (opt I) ∧ J.n < I.n ∧ ¬ bins J σ ≤ (17 * opt J) / 10 := by
  let w := l ++ N ++ r
  have hnd : (l ++ M ++ r).Nodup := hw ▸ List.nodup_ofFn_ofInjective π.injective
  have hout (j : Label I) (hj : j ∈ M) : j ∉ l ∧ j ∉ r := by
    have h₁ := List.disjoint_of_nodup_append (hnd.of_append_left : (l ++ M).Nodup)
    have h₂ := List.disjoint_of_nodup_append hnd
    exact ⟨fun hjl => h₁ hjl hj, fun hjr => h₂ (List.mem_append_right l hj) hjr⟩
  obtain ⟨P, hsub, hperm⟩ := hsub
  have hwnd : w.Nodup := ((hperm.append_left l).append_right r).nodup_iff.mpr
    (hnd.sublist ((hsub.append_left l).append_right r))
  have hwb : b ∉ w := by simp [w, (hout b hb).1, (hout b hb).2, hbn]
  have hwp : 0 < w.length := by simp [w]; omega
  let J := mergedWordInstance I w hwp a b hfit
  let σ : Order J := Equiv.refl _
  have hlen := congrArg List.length hw
  simp only [word, List.length_ofFn, List.length_append] at hlen
  have hJlen : J.n < I.n := by
    change w.length < I.n
    simp only [w, List.length_append]
    omega
  have ht : (word I π).take I.n = word I π := List.take_of_length_le (by simp [word])
  have hstates : (runFrom [] (w.map (mergedSize I a b))).Perm (stateAfter I π I.n) := by
    rw [stateAfter, ht, hw]
    simp only [w, List.map_append, runFrom_append]
    rw [map_mergedSize_of_absent I a b l (hout a ha).1,
      map_mergedSize_of_absent I a b r (hout a ha).2]
    exact runFrom_perm_of_perm hrun _
  have hbcount : bins J σ = bins I π := (bins_mergedWordInstance I w hwp a b hfit).trans
    hstates.length_eq
  have hfeas : Feasible J (opt I) := feasible_mergedWordInstance I w hwp hwnd a b hwb hfit p hp he
  have hopt : opt J ≤ opt I := (opt_spec J).2.2 _ hfeas
  refine ⟨J, σ, ?_, hbcount, hfeas, hJlen, ?_⟩
  · intro j
    change ∃ q : ℚ, mergedSize I a b (w.get j) = q
    by_cases h : w.get j = a
    · obtain ⟨q, hq⟩ := hrat a
      obtain ⟨q', hq'⟩ := hrat b
      exact ⟨q + q', by rw [mergedSize, if_pos h, hq, hq', Rat.cast_add]⟩
    · rw [mergedSize, if_neg h]
      exact hrat (w.get j)
  · intro hh
    exact hbad (hbcount ▸ hh.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 hopt)))

/-- Lemma 4.1(iii), merging case: an already adjacent opening pair in the
actual word cannot use the same chosen optimal row in a minimum-size violation. -/
theorem normalize_adjacent_opening_pair (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (p : Label I → Fin (opt I)) (hp : ∀ m, rowLoad I p m ≤ 1)
    (l r : List (Label I)) (a b : Label I) (hab : a ≠ b)
    (hw : word I π = l ++ [a, b] ++ r) (he : p a = p b)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (h₂ : target (runFrom [] (l.map I.size) ++ [I.size a]) (I.size b) =
      some (lastSlot (runFrom [] (l.map I.size)) (I.size a))) :
    ∃ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) ∧
      bins J σ = bins I π ∧ Feasible J (opt I) ∧ J.n < I.n ∧ ¬ bins J σ ≤ (17 * opt J) / 10 := by
  have hf := ((target_eq_some_iff _ _ _).mp h₂).1
  rw [get_lastSlot] at hf
  apply merge_block_perm_violation I π hrat hbad p hp l [a, b] [a] r a b hw
    ⟨[a], List.Sublist.cons₂ a (List.Sublist.cons b List.Sublist.slnil), List.Perm.refl _⟩
    (by simp) (by simp) (by simp) (by simp) (by simpa using hab.symm) he hf
  simp only [List.map_cons, List.map_nil, mergedSize]
  exact List.Perm.of_eq (merge_opening_pair _ _ _ (I.size_pos b).le h₁ h₂).symm

/-- Lemma 4.1(iv), merging cases after the opening triple is adjacent.
If the first pair is already separated in the selected optimum, the remaining
possible collisions are precisely the two covered by `he`. -/
theorem normalize_adjacent_opening_triple (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (p : Label I → Fin (opt I)) (hp : ∀ m, rowLoad I p m ≤ 1)
    (l r : List (Label I)) (a b c : Label I) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : word I π = l ++ [a, b, c] ++ r) (ha : I.size a ≤ 1 / 2)
    (he : p a = p c ∨ p b = p c)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (h₂ : target (runFrom [] (l.map I.size) ++ [I.size a]) (I.size b) =
      some (lastSlot (runFrom [] (l.map I.size)) (I.size a)))
    (h₃ : target (runFrom [] (l.map I.size) ++ [I.size a + I.size b]) (I.size c) =
      some (lastSlot (runFrom [] (l.map I.size)) (I.size a + I.size b))) :
    ∃ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) ∧
      bins J σ = bins I π ∧ Feasible J (opt I) ∧ J.n < I.n ∧ ¬ bins J σ ≤ (17 * opt J) / 10 := by
  have hf := ((target_eq_some_iff _ _ _).mp h₃).1
  rw [get_lastSlot] at hf
  have hsub : List.Sublist [a, b] [a, b, c] :=
    List.Sublist.cons₂ a (List.Sublist.cons₂ b (List.Sublist.cons c List.Sublist.slnil))
  have hcn : c ∉ [a, b] := by simp [hac.symm, hbc.symm]
  rcases he with h | h
  · apply merge_block_perm_violation I π hrat hbad p hp l [a, b, c] [a, b] r a c hw
      ⟨_, hsub, List.Perm.refl _⟩ (by simp) (by simp) (by simp) (by simp) hcn h
      (by linarith [I.size_pos b])
    simp [mergedSize, hab.symm]
    exact List.Perm.of_eq (merge_opening_triple_first _ _ _ _ ha (I.size_pos c).le h₁ h₂ h₃).symm
  · apply merge_block_perm_violation I π hrat hbad p hp l [a, b, c] [a, b] r b c hw
      ⟨_, hsub, List.Perm.refl _⟩ (by simp) (by simp) (by simp) (by simp) hcn h
      (by linarith [I.size_pos a])
    simp [mergedSize, hab]
    exact List.Perm.of_eq (merge_opening_triple_second _ _ _ _ ha (I.size_pos c).le h₁ h₂ h₃).symm

theorem survivingWord_all {α : Type*} (q : ℕ) (t : List (α × ℕ))
    (h : ∀ z ∈ t, z.2 ≠ q) : survivingWord q t = t.map Prod.fst := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨a, i⟩ := z
    simp [survivingWord, h (a, i) (by simp), ← ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem taggedRun_labels {α : Type*} (size : α → ℝ) (s : State) (g : List α) :
    (taggedRun size s g).map Prod.fst = g := by
  induction g generalizing s with
  | nil => rfl
  | cons a g ih => simp [taggedRun, ih]

theorem untouched_load {α : Type*} (size : α → ℝ) (s : State) (g : List α) (q : ℕ)
    (h : ∀ z ∈ taggedRun size s g, z.2 ≠ q) :
    BFAbsolute.Cut.load (runFrom s (g.map size)) q = BFAbsolute.Cut.load s q := by
  induction g generalizing s with
  | nil => rfl
  | cons a g ih =>
    have he : targetIndex s (size a) ≠ q := h (a, targetIndex s (size a)) (by simp [taggedRun])
    have hh (z) (hz : z ∈ taggedRun size (step s (size a)) g) : z.2 ≠ q :=
      h z (by simp [taggedRun, hz])
    change BFAbsolute.Cut.load (runFrom (step s (size a)) (g.map size)) q = _
    rw [ih _ hh, BFAbsolute.Cut.load_step]
    change BFAbsolute.Cut.load s q + (if q = targetIndex s (size a) then size a else 0) = _
    simp [Ne.symm he]

/-- During a gap without receipts to the opener's bin, omitting the opener
replays exactly the state obtained by erasing that bin. The erased load is
still the opener size. This is the replay portion of Lemma 4.1(iii). -/
theorem replay_opening_gap {α : Type*} (size : α → ℝ) (s : State) (x : ℝ) (g : List α)
    (hgap : ∀ z ∈ taggedRun size (s ++ [x]) g, z.2 ≠ s.length) :
    runFrom s (g.map size) = (runFrom (s ++ [x]) (g.map size)).eraseIdx s.length ∧
    BFAbsolute.Cut.load (runFrom (s ++ [x]) (g.map size)) s.length = x := by
  have hs : (s ++ [x]).eraseIdx s.length = s := by
    rw [List.eraseIdx_append_of_length_le le_rfl]
    simp
  have hr := (replay_after_erase size (s ++ [x]) g s.length).1
  rw [hs, survivingWord_all _ _ hgap, taggedRun_labels] at hr
  refine ⟨hr, (untouched_load size (s ++ [x]) g s.length hgap).trans ?_⟩
  change BFAbsolute.Cut.load (s ++ [x]) (lastSlot s x).val = x
  rw [BFAbsolute.Cut.load_eq_get, get_lastSlot]

/-- Tie-aware local form of postponing an opener. The moved opener opens a
new bin; then the next actual step leaves the same load multiset regardless
of any ties. If no surviving bin has the same load as the moved opener, the
second item also goes into that new bin, giving actual adjacency. -/
theorem postpone_opening_at_cut (T : State) (i : Fin T.length) (x y : ℝ)
    (hx : T.get i = x) (hy : target T y = some i)
    (href : ∀ k : Fin T.length, k ≠ i → 1 < T.get k + x) :
    target (T.eraseIdx i.val) x = none ∧
    (step (step (T.eraseIdx i.val) x) y).Perm (step T y) ∧
    (x ∉ T.eraseIdx i.val → target (T.eraseIdx i.val ++ [x]) y = some (lastSlot (T.eraseIdx i.val) x)) := by
  let U := T.eraseIdx i.val
  have hnew : target U x = none := target_none_eraseIdx_of_survivor_refusal T x i.val
    (fun k hk => href k (fun he => hk (congrArg Fin.val he)))
  have hm : (U ++ [x]).Perm T := by
    have hp : (x :: U).Perm T := by
      rw [← hx]
      exact List.getElem_cons_eraseIdx_perm i.isLt
    exact (List.perm_append_comm (l₁ := U) (l₂ := [x])).trans hp
  have hstep : step U x = U ++ [x] := by simp [step, hnew]
  refine ⟨hnew, hstep ▸ step_perm_of_perm hm y, ?_⟩
  intro hne
  obtain ⟨hfit, hmax, _⟩ := (target_eq_some_iff _ _ _).mp hy
  have hmem (k : Fin (U ++ [x]).length) : (U ++ [x]).get k ∈ T :=
    hm.mem_iff.mp (List.get_mem _ _)
  apply (target_eq_some_iff _ _ _).mpr
  refine ⟨by rwa [get_lastSlot, ← hx], ?_, ?_⟩
  · intro k hk
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hmem k)
    have h := hmax j (by rwa [hj])
    rw [hj, hx] at h
    simpa only [get_lastSlot] using h
  · intro k _ he
    have hk := k.isLt
    have hb : k.val ≤ U.length := by simpa using (Nat.le_of_lt_succ (by simpa using hk) : k.val ≤ U.length)
    by_contra! hn
    have hkl : k.val < U.length := hn
    have hget : (U ++ [x]).get k = U[k.val] := by
      simp [List.get_eq_getElem, List.getElem_append_left hkl]
    rw [get_lastSlot, hget] at he
    exact hne (he ▸ List.getElem_mem hkl)

open BFAbsolute.Cut in
/-- The same-optimal-row part of Lemma 4.1(iii), even when the opening pair
is separated by an arbitrary gap. Erase the opener during the gap and put
the merged label at the second arrival. The merged label opens a bin; the
post-block configurations are permutations, sufficient for the common suffix.
No assumption on equal loads or on tie behavior is added. -/
theorem normalize_opening_pair_with_gap (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (p : Label I → Fin (opt I)) (hp : ∀ k, rowLoad I p k ≤ 1)
    (l g r : List (Label I)) (a b : Label I)
    (hw : word I π = l ++ ([a] ++ g ++ [b]) ++ r) (he : p a = p b)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size))
      (I.size b) = (runFrom [] (l.map I.size)).length) :
    ∃ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) ∧
      bins J σ = bins I π ∧ Feasible J (opt I) ∧ J.n < I.n ∧ ¬ bins J σ ≤ (17 * opt J) / 10 := by
  let s := runFrom [] (l.map I.size)
  let x := I.size a
  let y := I.size b
  let T := runFrom (s ++ [x]) (g.map I.size)
  obtain ⟨hproject, hload⟩ := replay_opening_gap I.size s x g hgap
  have hindex : s.length < T.length := by
    by_contra! hn
    rw [load_eq_zero_of_ge _ hn] at hload
    linarith [I.size_pos a, show 0 < x from I.size_pos a]
  let i : Fin T.length := ⟨s.length, hindex⟩
  have hx : T.get i = x := by
    change load T i.val = x at hload
    rwa [load_eq_get] at hload
  have hy : target T y = some i := by
    change targetIndex T y = s.length at h₂
    cases h : target T y with
    | none => simp [targetIndex, h] at h₂; omega
    | some k =>
      have hk : k.val = s.length := by simpa [targetIndex, h] using h₂
      rw [show k = i from Fin.ext hk]
  have hfit := ((target_eq_some_iff _ _ _).mp hy).1
  rw [hx] at hfit
  let pre := l ++ [a] ++ g
  have hw' : word I π = pre ++ (b :: r) := by simpa [pre, List.append_assoc] using hw
  have hn : pre.length ≤ I.n := by
    have h := congrArg List.length hw'
    simp [word] at h
    omega
  have htake : (word I π).take pre.length = pre := by
    rw [hw', List.take_append_of_le_length le_rfl, List.take_length]
  have hpre : stateAfter I π pre.length = T := by
    rw [stateAfter, htake]
    simp only [pre, List.map_append, runFrom_append, List.map_cons, List.map_nil]
    change runFrom (step s x) (g.map I.size) = T
    simp [T, step, x, s, h₁]
  have href (k : Fin T.length) (hk : k ≠ i) : 1 < T.get k + x := by
    have aux (V : State) (hEq : V = T)
        (hpair : ∀ a b : Fin V.length, a ≠ b → 1 < V.get a + V.get b) :
        1 < T.get k + T.get i := by
      subst V
      exact hpair k i hk
    have hh := aux _ hpre (pair_load_gt_one I π pre.length hn)
    rwa [hx] at hh
  have hopen : target (T.eraseIdx i.val) (x + y) = none := by
    apply target_none_eraseIdx_of_survivor_refusal
    intro k hk
    have h := href k (fun h => hk (congrArg Fin.val h))
    linarith [show 0 < y from I.size_pos b]
  have hpost : ((T.eraseIdx i.val) ++ [x + y]).Perm (step T y) := by
    have h := List.set_perm_cons_eraseIdx i.isLt (x + y)
    have h' : (step T y).Perm ((x + y) :: T.eraseIdx i.val) := by
      simp only [step, hy, hx]
      exact h
    exact List.perm_append_comm.trans h'.symm
  have hnd : ([a] ++ g ++ [b]).Nodup := by
    have hh : (l ++ ([a] ++ g ++ [b]) ++ r).Nodup := hw ▸ List.nodup_ofFn_ofInjective π.injective
    exact hh.of_append_left.of_append_right
  have hag : a ∉ g := (List.nodup_cons.mp hnd.of_append_left).1
  have hbn : b ∉ g ++ [a] := by
    have hd := List.disjoint_of_nodup_append hnd
    intro hb
    rcases List.mem_append.mp hb with hg | ha
    · exact hd (List.mem_append_right _ hg) (by simp)
    · exact hd (List.mem_append_left _ ha) (by simp)
  have hs : ∃ P, P.Sublist ([a] ++ g ++ [b]) ∧ (g ++ [a]).Perm P :=
    ⟨[a] ++ g, List.sublist_append_left _ _, List.perm_append_comm⟩
  apply merge_block_perm_violation I π hrat hbad p hp l ([a] ++ g ++ [b]) (g ++ [a]) r a b hw hs
    (by simp) (by simp) (by simp) (by simp) hbn he hfit
  simp only [List.map_append, runFrom_append, List.map_cons, List.map_nil]
  rw [map_mergedSize_of_absent I a b g hag]
  change (step (runFrom s (g.map I.size)) (mergedSize I a b a)).Perm
    (step (runFrom (step s x) (g.map I.size)) y)
  have hsx : step s x = s ++ [x] := by simp [step, s, x, h₁]
  rw [hsx, hproject, mergedSize, if_pos rfl]
  change (step (T.eraseIdx i.val) (x + y)).Perm (step T y)
  simpa only [step, hopen] using hpost

/-- In an item-minimal rational violation, the first two receipts of a BF bin
must be in distinct selected optimal rows, even before requiring adjacency. -/
theorem minimal_opening_pair_rows_ne (I : Instance) (π : Order I)
    (hrat : ∀ a, ∃ q : ℚ, I.size a = q) (hbad : ¬ bins I π ≤ (17 * opt I) / 10)
    (hmin : ∀ (J : Instance) (σ : Order J), (∀ a, ∃ q : ℚ, J.size a = q) →
      (¬ bins J σ ≤ (17 * opt J) / 10) → I.n ≤ J.n)
    (p : Label I → Fin (opt I)) (hp : ∀ k, rowLoad I p k ≤ 1)
    (l g r : List (Label I)) (a b : Label I)
    (hw : word I π = l ++ ([a] ++ g ++ [b]) ++ r)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size))
      (I.size b) = (runFrom [] (l.map I.size)).length) : p a ≠ p b := by
  intro he
  obtain ⟨J, σ, hJrat, _, _, hshort, hJbad⟩ :=
    normalize_opening_pair_with_gap I π hrat hbad p hp l g r a b hw he h₁ hgap h₂
  exact (not_lt_of_ge (hmin J σ hJrat hJbad)) hshort

open BFAbsolute.Cut in
private theorem load_mono_runFrom (s : State) (w : List ℝ) (k : ℕ)
    (hw : ∀ a ∈ w, 0 ≤ a) : load s k ≤ load (runFrom s w) k := by
  induction w generalizing s with
  | nil => exact le_rfl
  | cons a w ih =>
    have hstep : load s k ≤ load (step s a) k := by
      rw [load_step]
      split
      · exact le_add_of_nonneg_right (hw a (by simp))
      · simp
    exact hstep.trans (ih (step s a) (fun b hb => hw b (List.mem_cons_of_mem _ hb)))

open BFAbsolute.Cut in
/-- The operational reordering of (iv). After the adjacent opening pair,
the gap has no receipt in the new bin and opens no new bin. When the opener
is non-huge, both pair items reject the older bins, also after replaying
that gap first. Re-appending the pair gives exactly the same ordered state
before the third arrival, not just the same load multiset. -/
theorem postpone_opening_pair_before_third_targets {α : Type*} (size : α → ℝ) (s : State) (x y : ℝ)
    (g : List α) (hx : x ≤ 1 / 2) (hg : ∀ a ∈ g, 0 ≤ size a)
    (h₁ : target s x = none) (h₂ : target (s ++ [x]) y = some (lastSlot s x))
    (hgap : ∀ z ∈ taggedRun size (s ++ [x + y]) g, z.2 ≠ s.length)
    (hlen : (runFrom (s ++ [x + y]) (g.map size)).length = s.length + 1) :
    let U := runFrom s (g.map size)
    target U x = none ∧ target (U ++ [x]) y = some (lastSlot U x) ∧ U.length = s.length ∧
      runFrom U [x, y] = runFrom (s ++ [x + y]) (g.map size) := by
  dsimp only
  let T := runFrom (s ++ [x + y]) (g.map size)
  let U := runFrom s (g.map size)
  obtain ⟨hU, hload⟩ := replay_opening_gap size s (x + y) g hgap
  change U = T.eraseIdx s.length at hU
  change load T s.length = x + y at hload
  have hi : s.length < T.length := by change s.length < (runFrom (s ++ [x + y]) (g.map size)).length; omega
  have hl : T.length = s.length + 1 := hlen
  have hUlen : U.length = s.length := by
    rw [hU, List.length_eraseIdx, if_pos hi, hl]
    omega
  have href (z : ℝ) (hz : target s z = none) : target U z = none := (target_eq_none_iff _ _).mpr (fun k => by
    let j : Fin s.length := ⟨k.val, by rw [← hUlen]; exact k.isLt⟩
    have hm := load_mono_runFrom s (g.map size) k.val (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hg a ha)
    change load s j.val ≤ load U k.val at hm
    rw [load_eq_get, load_eq_get] at hm
    have hh := (target_eq_none_iff _ _).mp hz j
    linarith)
  have hX := href x h₁
  have hY := href y (second_opening_refuses s x y hx h₁ h₂)
  have hfit := ((target_eq_some_iff _ _ _).mp h₂).1
  rw [get_lastSlot] at hfit
  have hUx : step U x = U ++ [x] := by simp [step, hX]
  have he : runFrom U [x, y] = U ++ [x + y] := by
    change step (step U x) y = _
    rw [hUx, push_lastSlot _ _ _ (target_lastSlot_of_refusals U x y hY hfit)]
  let i : Fin T.length := ⟨s.length, hi⟩
  have hget : T.get i = x + y := by
    change load T i.val = _ at hload
    rwa [load_eq_get] at hload
  have hstate : T = U ++ [x + y] := by
    conv_lhs => rw [← List.take_of_length_le (show T.length ≤ s.length + 1 by omega)]
    rw [List.take_succ_eq_append_getElem hi, hU, List.eraseIdx_eq_take_drop_succ,
      List.drop_eq_nil_of_le (show T.length ≤ s.length + 1 by omega), List.append_nil]
    simpa only [List.get_eq_getElem, i] using congrArg (fun z => T.take s.length ++ [z]) hget
  exact ⟨hX, target_lastSlot_of_refusals U x y hY hfit, hUlen, he.trans hstate.symm⟩

theorem postpone_opening_pair_before_third {α : Type*} (size : α → ℝ) (s : State) (x y : ℝ)
    (g : List α) (hx : x ≤ 1 / 2) (hg : ∀ a ∈ g, 0 ≤ size a)
    (h₁ : target s x = none) (h₂ : target (s ++ [x]) y = some (lastSlot s x))
    (hgap : ∀ z ∈ taggedRun size (s ++ [x + y]) g, z.2 ≠ s.length)
    (hlen : (runFrom (s ++ [x + y]) (g.map size)).length = s.length + 1) :
    runFrom (runFrom s (g.map size)) [x, y] = runFrom (s ++ [x + y]) (g.map size) :=
  (postpone_opening_pair_before_third_targets size s x y g hx hg h₁ h₂ hgap hlen).2.2.2

/-- A genuine rational violation with a chosen optimal assignment. The
measure can depend on that assignment as well as on the BF trace. -/
structure NormalizationCandidate where
  I : Instance
  π : Order I
  assignment : Label I → Fin (opt I)
  feasible : ∀ m, rowLoad I assignment m ≤ 1
  rational : ∀ a, ∃ q : ℚ, I.size a = q
  violates : ¬ bins I π ≤ (17 * opt I) / 10

/-- The item count, followed by the three defect counts of Appendix C. -/
abbrev NormalizationMeasure := ℕ × ℕ × ℕ × ℕ

def NormalizationLess : NormalizationMeasure → NormalizationMeasure → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

private theorem normalizationLess_wf : WellFounded NormalizationLess :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

/-- Any strict item-count reduction decreases the lexicographic measure,
regardless of changes to the chosen optimal assignment or other defects. -/
theorem normalizationLess_of_items {x y : NormalizationMeasure} (h : x.1 < y.1) :
    NormalizationLess x y := Prod.Lex.left _ _ h

/-- Simultaneous-minimality interface for Appendix C. To instantiate it one
must still define the three actual defect counts and supply a verified strict
downstep for each failed condition. Existence of a rational violation alone
does not discharge these premises. -/
theorem normalize_of_lex_reductions {m : ℕ}
    (singletonDefects pairDefects tripleDefects : NormalizationCandidate → ℕ)
    (condition : Fin m → NormalizationCandidate → Prop) (hex : Nonempty NormalizationCandidate)
    (down : ∀ (j : Fin m) (x : NormalizationCandidate), ¬ condition j x →
      ∃ y : NormalizationCandidate,
        NormalizationLess (y.I.n, singletonDefects y, pairDefects y, tripleDefects y)
          (x.I.n, singletonDefects x, pairDefects x, tripleDefects x)) :
    ∃ x : NormalizationCandidate, ∀ j, condition j x := by
  classical
  let measure (x : NormalizationCandidate) : NormalizationMeasure :=
    (x.I.n, singletonDefects x, pairDefects x, tripleDefects x)
  have hw : WellFounded (fun y x => NormalizationLess (measure y) (measure x)) :=
    InvImage.wf measure normalizationLess_wf
  have hu : (Set.univ : Set NormalizationCandidate).Nonempty := ⟨Classical.choice hex, Set.mem_univ _⟩
  obtain ⟨x, _, hmin⟩ := hw.has_min Set.univ hu
  refine ⟨x, fun j => ?_⟩
  by_contra h
  obtain ⟨y, hy⟩ := down j x h
  exact hmin y (Set.mem_univ _) hy

end BFAbsolute.DosaSgall
