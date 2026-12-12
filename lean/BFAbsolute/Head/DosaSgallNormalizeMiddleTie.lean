import BFAbsolute.Head.DosaSgallNormalizeMiddle

/-! Label-preserving suffix transport for the non-tied Appendix C splice. -/

namespace BFAbsolute.DosaSgall

open BFShared

/-- A fixed rank permutation identifies the existing bins and fixes every
not-yet-opened rank. Option-valued loads include out-of-range indices. -/
structure RankMatch (e : Equiv.Perm ℕ) (s t : State) : Prop where
  len : s.length = t.length
  loads : ∀ j, t[e j]? = s[j]?
  future : ∀ j, s.length ≤ j → e j = j

namespace RankMatch

private theorem valid {e : Equiv.Perm ℕ} {s t : State} (h : RankMatch e s t) (j : ℕ) :
    e j < t.length ↔ j < s.length := by
  by_cases hj : j < s.length
  · obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp ((h.loads j).trans (List.getElem?_eq_getElem hj))
    simp [hk, hj]
  · have hk := List.getElem?_eq_none_iff.mp ((h.loads j).trans (List.getElem?_eq_none (by omega)))
    simp [hj, not_lt_of_ge hk]

private def equiv {e : Equiv.Perm ℕ} {s t : State} (h : RankMatch e s t) : Fin s.length ≃ Fin t.length where
  toFun := fun i => ⟨e i.val, (h.valid i.val).mpr i.isLt⟩
  invFun := fun i => ⟨e.symm i.val, (h.valid (e.symm i.val)).mp (by simp)⟩
  left_inv := fun i => Fin.ext (e.symm_apply_apply i.val)
  right_inv := fun i => Fin.ext (e.apply_symm_apply i.val)

private theorem get_equiv {e : Equiv.Perm ℕ} {s t : State} (h : RankMatch e s t) (i : Fin s.length) :
    t.get (h.equiv i) = s.get i := by
  have hj := (h.equiv i).isLt
  have he := h.loads i.val
  change t[(h.equiv i).val]? = s[i.val]? at he
  simpa only [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hj, Option.some.injEq,
    List.get_eq_getElem] using he

/-- A unique maximizing load forces the same labelled destination after a
rank permutation, even though the states' tie priority order may differ. -/
theorem step_match {e : Equiv.Perm ℕ} {s t : State} (h : RankMatch e s t) (x : ℝ) (hs : s.Nodup) :
    RankMatch e (step s x) (step t x) ∧ targetIndex t x = e (targetIndex s x) := by
  cases ht : target s x with
  | none =>
    have ht' : target t x = none := (target_eq_none_iff _ _).mpr (fun j => by
      obtain ⟨i, rfl⟩ := h.equiv.surjective j
      rw [h.get_equiv]
      exact (target_eq_none_iff _ _).mp ht i)
    simp only [step, targetIndex, ht, ht', Option.map_none, Option.getD_none]
    refine ⟨⟨by simp [h.len], ?_, ?_⟩, h.len.symm.trans (h.future _ le_rfl).symm⟩
    · intro j
      by_cases hj : j < s.length
      · rw [List.getElem?_append_left hj, List.getElem?_append_left ((h.valid j).mpr hj)]
        exact h.loads j
      · have hf := h.future j (by omega)
        have htj : t.length ≤ j := h.len ▸ (Nat.le_of_not_gt hj)
        rw [hf, List.getElem?_append_right htj, List.getElem?_append_right (Nat.le_of_not_gt hj), h.len]
    · intro j hj
      exact h.future j (by simpa using (show s.length ≤ j from (by simp at hj; omega)))
  | some i =>
    obtain ⟨hfit, hmax, _⟩ := (target_eq_some_iff _ _ _).mp ht
    have ht' : target t x = some (h.equiv i) := by
      apply (target_eq_some_iff _ _ _).mpr
      refine ⟨by rwa [h.get_equiv], ?_, ?_⟩
      · intro j hj
        obtain ⟨k, rfl⟩ := h.equiv.surjective j
        rw [h.get_equiv] at hj
        rw [h.get_equiv, h.get_equiv]
        exact hmax k hj
      · intro j _ he
        obtain ⟨k, rfl⟩ := h.equiv.surjective j
        rw [h.get_equiv, h.get_equiv] at he
        have hk : k = i := (hs.get_inj_iff).mp he
        rw [hk]
    simp only [step, targetIndex, ht, ht', Option.map_some, Option.getD_some]
    refine ⟨⟨by simp [h.len], ?_, ?_⟩, rfl⟩
    · intro j
      change (t.set (e i.val) (t.get (h.equiv i) + x))[e j]? = (s.set i.val (s.get i + x))[j]?
      rw [h.get_equiv]
      by_cases hj : j = i.val
      · subst j
        rw [List.getElem?_set_self i.isLt, List.getElem?_set_self ((h.valid i.val).mpr i.isLt)]
      · rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_set_ne (fun he => hj (e.injective he).symm)]
        exact h.loads j
    · intro j hj
      exact h.future j (by simpa using hj)

end RankMatch

/-- The required no-load-tie premise is checked on the original pre-arrival
states of the suffix only. No condition is imposed on its final state. -/
def TieFreeSuffix {α : Type*} (size : α → ℝ) (s : State) : List α → Prop
  | [] => True
  | a :: l => s.Nodup ∧ TieFreeSuffix size (step s (size a)) l

/-- Exact labelled suffix transport: fixed rank relabelling at every arrival,
not just equality of final load multisets. -/
theorem taggedRun_rankMatch {α : Type*} (size : α → ℝ) {s t : State} (e : Equiv.Perm ℕ)
    (hm : RankMatch e s t) (l : List α) (ht : TieFreeSuffix size s l) :
    taggedRun size t l = (taggedRun size s l).map (fun z => (z.1, e z.2)) ∧
    RankMatch e (runFrom s (l.map size)) (runFrom t (l.map size)) := by
  induction l generalizing s t with
  | nil => exact ⟨rfl, hm⟩
  | cons a l ih =>
    obtain ⟨hs, ht'⟩ := ht
    obtain ⟨hh, hd⟩ := hm.step_match (size a) hs
    obtain ⟨hword, hstate⟩ := ih hh ht'
    exact ⟨by simp [taggedRun, hd, hword], hstate⟩

/-- Move rank `r` to the end of the existing prefix, shifting only the
intervening ranks. Indices larger than `last` are fixed. -/
def postponeRank (r last : ℕ) (hr : r ≤ last) : Equiv.Perm ℕ where
  toFun i := if i = r then last else if r < i ∧ i ≤ last then i - 1 else i
  invFun i := if i = last then r else if r ≤ i ∧ i < last then i + 1 else i
  left_inv i := by
    dsimp only
    by_cases h : i = r
    · simp [h]
    · rw [if_neg h]
      by_cases hm : r < i ∧ i ≤ last
      · rw [if_pos hm, if_neg (by omega : i - 1 ≠ last), if_pos (by omega : r ≤ i - 1 ∧ i - 1 < last)]
        omega
      · rw [if_neg hm, if_neg (by omega : i ≠ last), if_neg (by omega : ¬ (r ≤ i ∧ i < last))]
  right_inv i := by
    dsimp only
    by_cases h : i = last
    · simp [h]
    · rw [if_neg h]
      by_cases hm : r ≤ i ∧ i < last
      · rw [if_pos hm, if_neg (by omega : i + 1 ≠ r), if_pos (by omega : r < i + 1 ∧ i + 1 ≤ last)]
        omega
      · rw [if_neg hm, if_neg (by omega : i ≠ r), if_neg (by omega : ¬ (r < i ∧ i ≤ last))]

/-- When the erased coordinate is appended unchanged, the states are matched
by the interval rotation of opening-order ranks. -/
theorem rankMatch_postponed (T : State) (i : Fin T.length) :
    RankMatch (postponeRank i.val (T.length - 1) (by omega)) T (T.eraseIdx i.val ++ [T.get i]) := by
  let n := T.length
  let r := i.val
  let U := T.eraseIdx r
  have hi : r < n := i.isLt
  have hl : U.length = n - 1 := by simp [U, n, List.length_eraseIdx, hi, r]
  refine ⟨by change n = (U ++ [T.get i]).length; simp [hl]; omega, ?_, ?_⟩
  · intro j
    change (U ++ [T.get i])[if j = r then n - 1 else if r < j ∧ j ≤ n - 1 then j - 1 else j]? = T[j]?
    by_cases hj : j = r
    · rw [if_pos hj, List.getElem?_append_right (by omega), hl, Nat.sub_self, hj]
      simp [r, List.get_eq_getElem]
    · rw [if_neg hj]
      by_cases h : r < j ∧ j ≤ n - 1
      · rw [if_pos h, List.getElem?_append_left (by omega)]
        rw [List.getElem?_eraseIdx_of_ge (by omega : r ≤ j - 1)]
        congr 1
        omega
      · rw [if_neg h]
        by_cases hjr : j < r
        · rw [List.getElem?_append_left (by omega)]
          exact List.getElem?_eraseIdx_of_lt hjr
        · have hn : (U ++ [T.get i]).length ≤ j := by simp [hl]; omega
          rw [List.getElem?_eq_none hn, List.getElem?_eq_none (by omega)]
  · intro j hj
    change (if j = r then n - 1 else if r < j ∧ j ≤ n - 1 then j - 1 else j) = j
    simp [show j ≠ r by omega, show ¬(r < j ∧ j ≤ n - 1) by omega]

open BFAbsolute.Cut in
/-- Postponing through a gap with no receipt to the opener, then replaying a
strictly tie-free suffix, transports every suffix label by the explicit rank
rotation. `href` is the final-cut refusal derived from pair separation on an
actual BF prefix. This theorem asserts no tie-free perturbation by itself. -/
theorem postpone_tagged_suffix {α : Type*} (size : α → ℝ) (s : State) (x : ℝ)
    (g l : List α) (hx : 0 < x)
    (hgap : ∀ z ∈ taggedRun size (s ++ [x]) g, z.2 ≠ s.length)
    (href : ∀ k : Fin (runFrom (s ++ [x]) (g.map size)).length, k.val ≠ s.length →
      1 < (runFrom (s ++ [x]) (g.map size)).get k + x)
    (hTie : TieFreeSuffix size (runFrom (s ++ [x]) (g.map size)) l) :
    let T := runFrom (s ++ [x]) (g.map size)
    ∃ h : s.length < T.length,
      let e := postponeRank s.length (T.length - 1) (by omega)
      taggedRun size (step (runFrom s (g.map size)) x) l =
        (taggedRun size T l).map (fun z => (z.1, e z.2)) ∧
      RankMatch e (runFrom T (l.map size)) (runFrom (step (runFrom s (g.map size)) x) (l.map size)) := by
  dsimp only
  let T := runFrom (s ++ [x]) (g.map size)
  obtain ⟨hproject, hload⟩ := replay_opening_gap size s x g hgap
  have hi : s.length < T.length := by
    by_contra! hn
    change load T s.length = x at hload
    rw [load_eq_zero_of_ge T hn] at hload
    linarith
  let i : Fin T.length := ⟨s.length, hi⟩
  have hget : T.get i = x := by
    change load T i.val = x at hload
    rwa [load_eq_get] at hload
  have hd := target_none_eraseIdx_of_survivor_refusal T x s.length href
  have hr : step (runFrom s (g.map size)) x = T.eraseIdx i.val ++ [T.get i] := by
    rw [hproject, step, hd, hget]
  refine ⟨hi, ?_⟩
  rw [hr]
  exact taggedRun_rankMatch size _ (rankMatch_postponed T i) l hTie

theorem taggedRun_append {α : Type*} (size : α → ℝ) (s : State) (l r : List α) :
    taggedRun size s (l ++ r) = taggedRun size s l ++ taggedRun size (runFrom s (l.map size)) r := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    change (a, targetIndex s (size a)) :: taggedRun size (step s (size a)) (l ++ r) =
      (a, targetIndex s (size a)) :: (taggedRun size (step s (size a)) l ++ _)
    rw [ih]
    rfl

theorem taggedRun_index_lt {α : Type*} (size : α → ℝ) (s : State) (l : List α)
    {z : α × ℕ} (hz : z ∈ taggedRun size s l) : z.2 < (runFrom s (l.map size)).length := by
  have hm (s : State) (w : List ℝ) : s.length ≤ (runFrom s w).length := by
    induction w generalizing s with
    | nil => exact le_rfl
    | cons x w ih => exact (length_le_step s x).trans (ih (step s x))
  induction l generalizing s with
  | nil => simp [taggedRun] at hz
  | cons a l ih =>
    simp only [taggedRun, List.mem_cons] at hz
    rcases hz with rfl | hz
    · change targetIndex s (size a) < (runFrom (step s (size a)) (l.map size)).length
      apply lt_of_lt_of_le _ (hm (step s (size a)) (l.map size))
      cases h : target s (size a) with
      | none => simp [targetIndex, step, h]
      | some i => simp [targetIndex, step, h]
    · exact ih (step s (size a)) hz

theorem survivingTags_all {α : Type*} (q : ℕ) (t : List (α × ℕ))
    (h : ∀ z ∈ t, z.2 ≠ q) : survivingTags q t = t.map (fun z => (z.1, eraseRank q z.2)) := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨a, i⟩ := z
    have hi := h (a, i) (by simp)
    simp [survivingTags, hi, ← ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

open BFAbsolute.Cut in
/-- Exact tagged trace of the adjacency move after the untouched prefix.
The opener tag moves past the gap, and every tag is transported by the same
rank permutation. The original second receipt can therefore be read as the
new second receipt of the postponed opener. -/
theorem postpone_tagged_gap_and_suffix {α : Type*} (size : α → ℝ) (s : State) (a : α)
    (g l : List α) (hx : 0 < size a)
    (hgap : ∀ z ∈ taggedRun size (s ++ [size a]) g, z.2 ≠ s.length)
    (href : ∀ k : Fin (runFrom (s ++ [size a]) (g.map size)).length, k.val ≠ s.length →
      1 < (runFrom (s ++ [size a]) (g.map size)).get k + size a)
    (hTie : TieFreeSuffix size (runFrom (s ++ [size a]) (g.map size)) l) :
    let T := runFrom (s ++ [size a]) (g.map size)
    ∃ hi : s.length < T.length,
      let e := postponeRank s.length (T.length - 1) (by omega)
      taggedRun size s (g ++ a :: l) =
        (taggedRun size (s ++ [size a]) g).map (fun z => (z.1, e z.2)) ++
          (a, e s.length) :: (taggedRun size T l).map (fun z => (z.1, e z.2)) ∧
      RankMatch e (runFrom T (l.map size)) (runFrom s ((g ++ a :: l).map size)) := by
  dsimp only
  let T := runFrom (s ++ [size a]) (g.map size)
  obtain ⟨hi, h⟩ := postpone_tagged_suffix size s (size a) g l hx hgap href hTie
  have hiT : s.length < T.length := hi
  let e := postponeRank s.length (T.length - 1) (by omega)
  have hlast : e s.length = T.length - 1 := by simp [e, postponeRank]
  have hd := target_none_eraseIdx_of_survivor_refusal T (size a) s.length href
  have hproject := (replay_opening_gap size s (size a) g hgap).1
  have hdel := (replay_after_erase size (s ++ [size a]) g s.length).2
  have hs : (s ++ [size a]).eraseIdx s.length = s := by
    rw [List.eraseIdx_append_of_length_le le_rfl]
    simp
  rw [hs, survivingWord_all _ _ hgap, taggedRun_labels, survivingTags_all _ _ hgap] at hdel
  have hg : taggedRun size s g = (taggedRun size (s ++ [size a]) g).map (fun z => (z.1, e z.2)) := by
    rw [hdel]
    apply List.map_congr_left
    intro z hz
    congr 1
    have hne := hgap z hz
    have hlt : z.2 < T.length := taggedRun_index_lt size (s ++ [size a]) g hz
    change (if s.length < z.2 then z.2 - 1 else z.2) =
      (if z.2 = s.length then T.length - 1 else if s.length < z.2 ∧ z.2 ≤ T.length - 1 then z.2 - 1 else z.2)
    by_cases h' : s.length < z.2
    · simp [h', hne, show z.2 ≤ T.length - 1 by omega]
    · simp [h', hne]
  have ha : targetIndex (runFrom s (g.map size)) (size a) = e s.length := by
    change targetIndex (runFrom s (g.map size)) (size a) = e s.length
    rw [hproject, hlast, targetIndex, hd]
    simp [List.length_eraseIdx, hi, T]
  refine ⟨hi, ?_, ?_⟩
  · rw [taggedRun_append, hg]
    change _ ++ (a, targetIndex (runFrom s (g.map size)) (size a)) :: _ = _
    rw [ha, h.1]
  · rw [List.map_append, runFrom_append]
    exact h.2

/-- Ordered adjacency in the arrival word. -/
inductive Adjacent {α : Type*} (a b : α) : List α → Prop
  | here (l) : Adjacent a b (a :: b :: l)
  | there (x : α) {l} : Adjacent a b l → Adjacent a b (x :: l)

theorem adjacent_cons_iff {α : Type*} {a b c : α} {l : List α} :
    Adjacent a b (c :: l) ↔ (c = a ∧ ∃ t, l = b :: t) ∨ Adjacent a b l := by
  constructor
  · intro h
    cases h with
    | here t => exact Or.inl ⟨rfl, t, rfl⟩
    | there _ h => exact Or.inr h
  · rintro (⟨rfl, t, rfl⟩ | h)
    · exact .here _
    · exact .there _ h

theorem Adjacent.erase_middle {α : Type*} {a b x : α} (l r : List α)
    (ha : a ≠ x) (hb : b ≠ x) (h : Adjacent a b (l ++ x :: r)) : Adjacent a b (l ++ r) := by
  induction l with
  | nil =>
    rcases adjacent_cons_iff.mp h with ⟨he, _⟩ | ht
    · exact (ha he.symm).elim
    · exact ht
  | cons c l ih =>
    rcases adjacent_cons_iff.mp h with ⟨he, t, ht⟩ | ht
    · cases l with
      | nil => exact (hb (List.cons.inj ht).1.symm).elim
      | cons d l =>
        have hd : d = b := (List.cons.inj ht).1
        subst c; subst d
        exact .here _
    · exact .there _ (ih ht)

theorem Adjacent.insert_before {α : Type*} {a b x d : α} (l r : List α)
    (hb : b ≠ d) (h : Adjacent a b (l ++ d :: r)) : Adjacent a b (l ++ x :: d :: r) := by
  induction l with
  | nil => exact .there _ h
  | cons c l ih =>
    rcases adjacent_cons_iff.mp h with ⟨he, t, ht⟩ | ht
    · cases l with
      | nil => exact (hb (List.cons.inj ht).1.symm).elim
      | cons z l =>
        have hz : z = b := (List.cons.inj ht).1
        subst c; subst z
        exact .here _
    · exact .there _ (ih ht)

/-- For a fixed family of labelled opening pairs, collect the pairs that
are not adjacent. This counts bins whenever the opening-pair map is injective. -/
noncomputable def nonadjacentPairs {α : Type*} [DecidableEq α]
    (P : Finset (α × α)) (w : List α) : Finset (α × α) := by
  classical
  exact P.filter (fun q => ¬ Adjacent q.1 q.2 w)

/-- Strict decrease of the (iii) adjacency defect once the labelled pairs
are transported. The old family `P` is also the new family; `hunique` says
other opening pairs use neither of the moved bin's first two labels at the
coordinates at risk of breaking adjacency. Other defects may also disappear. -/
theorem nonadjacentPairs_postpone_lt {α : Type*} [DecidableEq α] (P : Finset (α × α))
    (l g r : List α) (a b : α) (hab : (a, b) ∈ P)
    (hbad : ¬ Adjacent a b (l ++ a :: (g ++ b :: r)))
    (hunique : ∀ q ∈ P, q ≠ (a, b) → q.1 ≠ a ∧ q.2 ≠ a ∧ q.2 ≠ b) :
    (nonadjacentPairs P (l ++ g ++ a :: b :: r)).card <
      (nonadjacentPairs P (l ++ a :: (g ++ b :: r))).card := by
  classical
  have hfix : Adjacent a b (l ++ g ++ a :: b :: r) := by
    generalize l ++ g = p
    induction p with
    | nil => exact .here _
    | cons c p ih => exact .there c ih
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hp, hn⟩
    apply Finset.mem_filter.mpr
    refine ⟨hp, fun hh => hn ?_⟩
    have hne : q ≠ (a, b) := fun he => hn (he ▸ hfix)
    obtain ⟨h₁, h₂, h₃⟩ := hunique q hp hne
    have hd := Adjacent.erase_middle l (g ++ b :: r) h₁ h₂ hh
    rw [← List.append_assoc] at hd
    exact Adjacent.insert_before (l ++ g) r h₃ hd
  · intro he
    have ha : (a, b) ∈ nonadjacentPairs P (l ++ a :: (g ++ b :: r)) := Finset.mem_filter.mpr ⟨hab, hbad⟩
    have hb' : (a, b) ∈ nonadjacentPairs P (l ++ g ++ a :: b :: r) := he.symm ▸ ha
    have hn : ¬ Adjacent a b (l ++ g ++ a :: b :: r) := (Finset.mem_filter.mp hb').2
    exact hn hfix

/-- Keep the labelled receipts of one rank in arrival order. -/
def rankFiber {α : Type*} (q : ℕ) (t : List (α × ℕ)) : List α :=
  t.filterMap (fun z => if z.2 = q then some z.1 else none)

private theorem rankFiber_map {α : Type*} (e : Equiv.Perm ℕ) (k : ℕ) (t : List (α × ℕ)) :
    rankFiber (e k) (t.map (fun z => (z.1, e z.2))) = rankFiber k t := by
  rw [rankFiber, List.filterMap_map, rankFiber]
  congr 1
  funext z
  simp

private theorem rankFiber_cons {α : Type*} (k q : ℕ) (a : α) (l : List (α × ℕ)) :
    rankFiber k ((a, q) :: l) = if q = k then a :: rankFiber k l else rankFiber k l := by
  by_cases h : q = k <;> simp [rankFiber, h]

/-- The tape transformation proved for the strict no-tie adjacency move
preserves the entire ordered label fiber at the transported rank. -/
theorem rankFiber_postpone {α : Type*} (e : Equiv.Perm ℕ) (k q : ℕ) (a : α)
    (u g v : List (α × ℕ)) (hgap : ∀ z ∈ g, z.2 ≠ q) :
    rankFiber (e k) (u.map (fun z => (z.1, e z.2)) ++ g.map (fun z => (z.1, e z.2)) ++
      (a, e q) :: v.map (fun z => (z.1, e z.2))) = rankFiber k (u ++ (a, q) :: (g ++ v)) := by
  have he (s t : List (α × ℕ)) : rankFiber k (s ++ t) = rankFiber k s ++ rankFiber k t := by
    simp [rankFiber, List.filterMap_append]
  have he' (s t : List (α × ℕ)) : rankFiber (e k) (s ++ t) = rankFiber (e k) s ++ rankFiber (e k) t := by
    simp [rankFiber, List.filterMap_append]
  rw [he', he', rankFiber_map, rankFiber_map, he, rankFiber_cons, rankFiber_cons, rankFiber_map, he]
  by_cases hk : q = k
  · subst k
    have hg : rankFiber q g = [] := List.filterMap_eq_nil_iff.mpr (fun z hz => if_neg (hgap z hz))
    simp [hg]
  · simp [hk, List.append_assoc]

/-- The first two receipts of a rank, when there are two. -/
def openingPairAt {α : Type*} (k : ℕ) (t : List (α × ℕ)) : Option (α × α) :=
  match rankFiber k t with
  | a :: b :: _ => some (a, b)
  | _ => none

/-- The family of labelled opening pairs in the actual tape. Under distinct
labels this set counts bins, since pairs from distinct ranks are disjoint. -/
noncomputable def openingPairs {α : Type*} [Fintype α] [DecidableEq α]
    (t : List (α × ℕ)) : Finset (α × α) := by
  classical
  exact Finset.univ.filter (fun p => ∃ k, openingPairAt k t = some p)

theorem openingPair_members {α : Type*} {k : ℕ} {t : List (α × ℕ)} {p : α × α}
    (h : openingPairAt k t = some p) : (p.1, k) ∈ t ∧ (p.2, k) ∈ t := by
  have aux (x : α) (hx : x ∈ rankFiber k t) : (x, k) ∈ t := by
    obtain ⟨⟨y, j⟩, hj, he⟩ := List.mem_filterMap.mp hx
    by_cases hq : j = k
    · simp [hq] at he
      simpa [hq, he] using hj
    · simp [hq] at he
  unfold openingPairAt at h
  cases h' : rankFiber k t with
  | nil => simp [h'] at h
  | cons a l =>
    cases l with
    | nil => simp [h'] at h
    | cons b l =>
      have he : (a, b) = p := by simpa [h'] using h
      rw [← he]
      exact ⟨aux a (by simp [h']), aux b (by simp [h'])⟩

/-- Transport of all opening pairs through the actual tape splice. -/
theorem openingPairs_postpone_eq {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm ℕ) (q : ℕ) (a : α) (u g v : List (α × ℕ))
    (hgap : ∀ z ∈ g, z.2 ≠ q) :
    openingPairs (u.map (fun z => (z.1, e z.2)) ++ g.map (fun z => (z.1, e z.2)) ++
      (a, e q) :: v.map (fun z => (z.1, e z.2))) = openingPairs (u ++ (a, q) :: (g ++ v)) := by
  classical
  ext p
  simp only [openingPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  have he (k : ℕ) := congrArg (fun l => match l with | a :: b :: _ => some (a, b) | _ => none)
    (rankFiber_postpone e k q a u g v hgap)
  constructor
  · rintro ⟨k, hk⟩
    have h := he (e.symm k)
    rw [e.apply_symm_apply] at h
    exact ⟨e.symm k, h.symm.trans hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨e k, (he k).trans hk⟩

/-- Exact strict decrease for the non-adjacency component of (iii), on the
spliced actual tape. It is enough that labels in the original tape are
unique and the moved bin's original pair was nonadjacent. -/
theorem openingPairDefects_postpone_lt {α : Type*} [Fintype α] [DecidableEq α]
    (e : Equiv.Perm ℕ) (q : ℕ) (a b : α) (u g v : List (α × ℕ))
    (hgap : ∀ z ∈ g, z.2 ≠ q)
    (hn : ((u ++ (a, q) :: (g ++ v)).map Prod.fst).Nodup)
    (hpair : openingPairAt q (u ++ (a, q) :: (g ++ v)) = some (a, b))
    (hbad : ¬ Adjacent a b (u.map Prod.fst ++ a :: (g.map Prod.fst ++ b :: (v.map Prod.fst).drop 1)))
    (hv : v.map Prod.fst = b :: (v.map Prod.fst).drop 1) :
    (nonadjacentPairs
      (openingPairs (u.map (fun z => (z.1, e z.2)) ++ g.map (fun z => (z.1, e z.2)) ++
        (a, e q) :: v.map (fun z => (z.1, e z.2))))
      (u.map Prod.fst ++ g.map Prod.fst ++ a :: v.map Prod.fst)).card <
    (nonadjacentPairs (openingPairs (u ++ (a, q) :: (g ++ v)))
      (u.map Prod.fst ++ a :: (g.map Prod.fst ++ v.map Prod.fst))).card := by
  classical
  rw [openingPairs_postpone_eq e q a u g v hgap]
  let t := u ++ (a, q) :: (g ++ v)
  have ha : (a, b) ∈ openingPairs t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hpair⟩
  have hdis (p : α × α) (hp : p ∈ openingPairs t) (hne : p ≠ (a, b)) :
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.2 ≠ b := by
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hp).2
    have hkne : k ≠ q := by
      intro he
      subst k
      exact hne (Option.some.inj (hk.symm.trans hpair))
    have h₁ := openingPair_members hk
    have h₂ := openingPair_members hpair
    have aux (x y : α) (hx : (x, k) ∈ t) (hy : (y, q) ∈ t) : x ≠ y := by
      intro he
      have hh : (x, k) = (y, q) := List.inj_on_of_nodup_map hn hx hy he
      exact hkne (congrArg Prod.snd hh)
    exact ⟨aux _ _ h₁.1 h₂.1, aux _ _ h₁.2 h₂.1, aux _ _ h₁.2 h₂.2⟩
  have h := nonadjacentPairs_postpone_lt (openingPairs t) (u.map Prod.fst) (g.map Prod.fst)
    ((v.map Prod.fst).drop 1) a b ha hbad hdis
  rwa [← hv] at h

/-- The strict no-tie (iii) reordering on the whole actual BF word. It is a
permutation of the labelled input, preserves the actual BF count, and
strictly decreases the number of nonadjacent opening pairs of actual bins.
The prefix-cut refusal and tie-free suffix are explicit trace premises. -/
theorem postpone_opening_pair_defect_decreases {α : Type*} [Fintype α] [DecidableEq α]
    (size : α → ℝ) (l g r : List α) (a b : α) (hx : 0 < size a)
    (h₁ : target (runFrom [] (l.map size)) (size a) = none)
    (hgap : ∀ z ∈ taggedRun size (runFrom [] (l.map size) ++ [size a]) g,
      z.2 ≠ (runFrom [] (l.map size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map size) ++ [size a]) (g.map size)) (size b) =
      (runFrom [] (l.map size)).length)
    (href : ∀ k : Fin (runFrom (runFrom [] (l.map size) ++ [size a]) (g.map size)).length,
      k.val ≠ (runFrom [] (l.map size)).length →
      1 < (runFrom (runFrom [] (l.map size) ++ [size a]) (g.map size)).get k + size a)
    (hTie : TieFreeSuffix size (runFrom (runFrom [] (l.map size) ++ [size a]) (g.map size)) (b :: r))
    (hn : (l ++ a :: (g ++ b :: r)).Nodup) (hbad : ¬ Adjacent a b (l ++ a :: (g ++ b :: r))) :
    let old := l ++ a :: (g ++ b :: r)
    let new := l ++ g ++ a :: b :: r
    new.Perm old ∧ (runFrom [] (new.map size)).length = (runFrom [] (old.map size)).length ∧
      (nonadjacentPairs (openingPairs (taggedRun size [] new)) new).card <
        (nonadjacentPairs (openingPairs (taggedRun size [] old)) old).card := by
  dsimp only
  let s := runFrom [] (l.map size)
  let T := runFrom (s ++ [size a]) (g.map size)
  let u := taggedRun size [] l
  let G := taggedRun size (s ++ [size a]) g
  let v := taggedRun size T (b :: r)
  let old := l ++ a :: (g ++ b :: r)
  let new := l ++ g ++ a :: b :: r
  obtain ⟨hi, htrace, hmatch⟩ := postpone_tagged_gap_and_suffix size s a g (b :: r) hx hgap href hTie
  have hiT : s.length < T.length := hi
  let e := postponeRank s.length (T.length - 1) (by omega)
  have hs : step s (size a) = s ++ [size a] := by simp [step, s, h₁]
  have ho : taggedRun size [] old = u ++ (a, s.length) :: (G ++ v) := by
    change taggedRun size [] (l ++ a :: (g ++ b :: r)) = _
    rw [taggedRun_append]
    change u ++ (a, targetIndex s (size a)) :: taggedRun size (step s (size a)) (g ++ b :: r) = _
    rw [hs, taggedRun_append]
    simp [targetIndex, s, h₁, G, T, v]
  have hu : u.map (fun z => (z.1, e z.2)) = u := by
    conv_rhs => rw [← List.map_id (l := u)]
    apply List.map_congr_left
    intro z hz
    change (z.1, e z.2) = z
    have hz' : z.2 < s.length := taggedRun_index_lt size [] l hz
    have he : e z.2 = z.2 := by
      change (if z.2 = s.length then T.length - 1 else if s.length < z.2 ∧ z.2 ≤ T.length - 1 then
        z.2 - 1 else z.2) = z.2
      simp [show z.2 ≠ s.length by omega, show ¬ s.length < z.2 by omega]
    rw [he]
  have hnew : taggedRun size [] new = u.map (fun z => (z.1, e z.2)) ++
      G.map (fun z => (z.1, e z.2)) ++ (a, e s.length) :: v.map (fun z => (z.1, e z.2)) := by
    have hh : new = l ++ (g ++ a :: b :: r) := by simp [new, List.append_assoc]
    rw [hh, taggedRun_append]
    change u ++ taggedRun size s (g ++ a :: b :: r) = _
    rw [hu, List.append_assoc]
    exact congrArg (fun t => u ++ t) htrace
  have hv : v.map Prod.fst = b :: r := taggedRun_labels _ _ _
  have hG : G.map Prod.fst = g := taggedRun_labels _ _ _
  have hU : u.map Prod.fst = l := taggedRun_labels _ _ _
  have hUF : rankFiber s.length u = [] := List.filterMap_eq_nil_iff.mpr (fun z hz =>
    if_neg (ne_of_lt (taggedRun_index_lt size [] l hz)))
  have hGF : rankFiber s.length G = [] := List.filterMap_eq_nil_iff.mpr (fun z hz => if_neg (hgap z hz))
  have hpair : openingPairAt s.length (u ++ (a, s.length) :: (G ++ v)) = some (a, b) := by
    have happ (s' t' : List (α × ℕ)) : rankFiber s.length (s' ++ t') = rankFiber s.length s' ++ rankFiber s.length t' :=
      List.filterMap_append
    unfold openingPairAt
    rw [happ, hUF, List.nil_append, rankFiber_cons, if_pos rfl, happ, hGF, List.nil_append]
    have ht : rankFiber s.length v = b :: rankFiber s.length (taggedRun size (step T (size b)) r) := by
      change rankFiber s.length ((b, targetIndex T (size b)) :: _) = _
      rw [rankFiber_cons, if_pos h₂]
    rw [ht]
  refine ⟨?_, ?_, ?_⟩
  · have hh := (List.perm_append_comm (l₁ := g) (l₂ := [a])).append_left l |>.append_right (b :: r)
    simpa only [List.append_assoc, List.singleton_append] using hh
  · change (runFrom [] (new.map size)).length = (runFrom [] ((l ++ a :: (g ++ b :: r)).map size)).length
    have hn' : new = l ++ (g ++ a :: b :: r) := by simp [new, List.append_assoc]
    rw [hn', List.map_append, runFrom_append, List.map_append (l₁ := l), runFrom_append]
    change (runFrom s ((g ++ a :: b :: r).map size)).length =
      (runFrom (step s (size a)) ((g ++ b :: r).map size)).length
    rw [hs, List.map_append, runFrom_append]
    simpa only [List.map_append, runFrom_append] using hmatch.len.symm
  · have hnd : ((u ++ (a, s.length) :: (G ++ v)).map Prod.fst).Nodup := by
      rw [← ho, taggedRun_labels]
      exact hn
    have hbad' : ¬ Adjacent a b (u.map Prod.fst ++ a :: (G.map Prod.fst ++ b :: (v.map Prod.fst).drop 1)) := by
      simpa only [hv, hG, hU, List.drop_succ_cons, List.drop_zero] using hbad
    have hh := openingPairDefects_postpone_lt e s.length a b u G v hgap hnd hpair hbad'
      (by simp [hv])
    rw [← ho, ← hnew, hU, hG, hv] at hh
    exact hh

/-- A permutation of the actual label word can be represented as an order
of the same instance. Thus rational sizes and the chosen optimum are unchanged. -/
theorem exists_order_of_word_perm (I : Instance) (π : Order I) (w : List (Label I))
    (hw : w.Perm (word I π)) : ∃ σ : Order I, word I σ = w := by
  have hlen : w.length = I.n := by simpa [word] using hw.length_eq
  have hnd : w.Nodup := hw.nodup_iff.mpr (List.nodup_ofFn_ofInjective π.injective)
  let f : Label I → Label I := fun j => w.get (j.cast hlen.symm)
  have hinj : Function.Injective f := by
    intro i j he
    have hh : i.cast hlen.symm = j.cast hlen.symm := (hnd.get_inj_iff).mp he
    exact Fin.ext (congrArg (fun k : Fin w.length => k.val) hh)
  have hsur : Function.Surjective f := by
    intro a
    have ha : a ∈ word I π := List.mem_ofFn.mpr ⟨π.symm a, π.apply_symm_apply a⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hw.mem_iff.mpr ha)
    refine ⟨j.cast hlen, ?_⟩
    exact hj
  let σ : Order I := Equiv.ofBijective f ⟨hinj, hsur⟩
  refine ⟨σ, List.ext_getElem (by simp [word, hlen]) ?_⟩
  intro j hj₁ hj₂
  simp only [word, List.getElem_ofFn, Equiv.ofBijective_apply, σ, f, List.get_eq_getElem]
  rfl

/-- Number of actual BF bins with a nonadjacent opening pair. -/
noncomputable def openingAdjacencyDefect (I : Instance) (π : Order I) : ℕ :=
  (nonadjacentPairs (openingPairs (taggedRun I.size [] (word I π))) (word I π)).card

/-- The (iii) adjacency reduction in the strict no-tie model, as an order of
the same labelled instance. The true optimum and every optimal assignment
are unchanged. The theorem proves the strict drop of the adjacency component;
conditions on earlier lexicographic components are separate obligations. -/
theorem reorder_opening_pair_no_ties (I : Instance) (π : Order I)
    (l g r : List (Label I)) (a b : Label I) (hw : word I π = l ++ a :: (g ++ b :: r))
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)) (I.size b) =
      (runFrom [] (l.map I.size)).length)
    (href : ∀ k : Fin (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)).length,
      k.val ≠ (runFrom [] (l.map I.size)).length →
      1 < (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)).get k + I.size a)
    (hTie : TieFreeSuffix I.size (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)) (b :: r))
    (hbad : ¬ Adjacent a b (word I π)) :
    ∃ σ : Order I, word I σ = l ++ g ++ a :: b :: r ∧ bins I σ = bins I π ∧
      openingAdjacencyDefect I σ < openingAdjacencyDefect I π := by
  have hn : (l ++ a :: (g ++ b :: r)).Nodup := hw ▸ List.nodup_ofFn_ofInjective π.injective
  obtain ⟨hperm, hcount, hdef⟩ := postpone_opening_pair_defect_decreases I.size l g r a b
    (I.size_pos _) h₁ hgap h₂ href hTie hn (hw ▸ hbad)
  obtain ⟨σ, hσ⟩ := exists_order_of_word_perm I π _ (hw.symm ▸ hperm)
  refine ⟨σ, hσ, ?_, ?_⟩
  · have htake (τ : Order I) : (word I τ).take I.n = word I τ := List.take_of_length_le (by simp [word])
    rw [bins, bins, stateAfter, stateAfter, htake, htake, hσ, hw]
    exact hcount
  · simpa only [openingAdjacencyDefect, hσ, hw] using hdef

end BFAbsolute.DosaSgall
