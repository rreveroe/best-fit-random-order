import BFAbsolute.Head.DosaSgallNormalizeMiddleFourthMove

/-! Simultaneous normalization, with (iv) expressed at its actual BF cut. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

/-- Condition (iv) in cut form. Adjacent first two receipts are supplied by
(iii), and their actual opening/selection checks are derived from the
trace. `openingTripleAt` checks the rank's actual first three labels. The final
length check says that no bin opens between the first and third receipts. -/
def AdjacentOpeningTriplesAtCuts (x : NormalizationCandidate) : Prop :=
  ∀ (l g r : List (Label x.I)) (a b c : Label x.I),
    word x.I x.π = l ++ ([a, b] ++ g ++ [c]) ++ r → x.I.size a ≤ 1 / 2 →
    let s := runFrom [] (l.map x.I.size)
    openingTripleAt s.length (taggedRun x.I.size [] (word x.I x.π)) = some (a, b, c) →
    (stateAfter x.I x.π (l.length + 2 + g.length)).length = s.length + 1 →
    g = [] ∧ x.assignment a ≠ x.assignment c ∧ x.assignment b ≠ x.assignment c

private theorem openingAdjacencyDefect_eq_zero (I : Instance) (π : Order I)
    (h : ∀ p ∈ openingPairs (taggedRun I.size [] (word I π)), Adjacent p.1 p.2 (word I π)) :
    openingAdjacencyDefect I π = 0 := by
  classical
  unfold openingAdjacencyDefect
  have he : nonadjacentPairs (openingPairs (taggedRun I.size [] (word I π))) (word I π) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hp
    exact hh (h p hm)
  simp [he]

/-- Simultaneous (i), (ii), (iii), (iv) in cut form, and (v) for a single
rational generic violation. The fourth coordinate is the sum of actual
third-receipt gap lengths: unlike a count restricted to currently eligible
bins, this potential remains controlled when a move changes eligibility. -/
theorem normalize_rational_violation_with_triple_cuts
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x ∧
      AdjacentOpeningPairs x.val ∧ AdjacentOpeningTriplesAtCuts x.val := by
  classical
  obtain ⟨x, hx, hiii, hmin⟩ := normalize_rational_violation_i_ii_iii_v hex
    (fun d => openingTripleGapDefect d.I d.π)
  refine ⟨x, hx, hiii, ?_⟩
  intro l g r a b c hw ha
  dsimp only
  intro htrip hbefore
  obtain ⟨h₁, h₂⟩ := fourth_cut_opening_checks x.val.I x.val.π l g r a b c hw htrip
  obtain ⟨hgap, hlen, h₃⟩ := fourth_gap_premises x.val.I x.val.π l g r a b c hw h₁ h₂ htrip hbefore
  have hsep : ¬(x.val.assignment a = x.val.assignment c ∨ x.val.assignment b = x.val.assignment c) := by
    intro he
    obtain ⟨J, σ, hrat, _, _, hshort, hbad⟩ := normalize_opening_triple_with_gap x.val.I x.val.π
      x.val.rational x.val.violates x.val.assignment x.val.feasible l g r a b c hw ha he h₁ h₂ hgap hlen h₃
    obtain ⟨K, τ, hn, hKrat, hKgen, ho, hc, _⟩ := rational_generic_trace J σ hrat
    have hKbad : ¬ bins K τ ≤ (17 * opt K) / 10 := by
      intro hcap
      exact hbad (hc ▸ hcap.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 ho)))
    obtain ⟨p, hp⟩ := (opt_spec K).2.1
    let y : GenericNormalizationCandidate := ⟨⟨K, τ, p, hp, hKrat, hKbad⟩, hKgen⟩
    exact (not_lt_of_ge (hx.minimal.items y)) (hn.symm.trans_lt hshort)
  refine ⟨?_, fun h => hsep (Or.inl h), fun h => hsep (Or.inr h)⟩
  by_contra hne
  have hAdj (p : Label x.val.I × Label x.val.I)
      (hp : p ∈ openingPairs (taggedRun x.val.I.size [] (word x.val.I x.val.π))) :
      Adjacent p.1 p.2 (word x.val.I x.val.π) := by
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hp).2
    exact (hiii q p.1 p.2 hq).1
  obtain ⟨σ, _, hc, hs, _, hAdj', hgaplt⟩ := reorder_opening_triple_fourth_descent
    x.val.I x.val.π l g r a b c hne hw ha h₁ h₂ htrip hbefore hAdj
  have hb : ¬ bins x.val.I σ ≤ (17 * opt x.val.I) / 10 := by
    rw [hc]
    exact x.val.violates
  let y : GenericNormalizationCandidate :=
    ⟨⟨x.val.I, σ, x.val.assignment, x.val.feasible, x.val.rational, hb⟩, x.property⟩
  apply hmin
  refine ⟨y, ?_⟩
  change NormalizationLess
    (x.val.I.n, singletonViolations x.val.I σ, openingAdjacencyDefect x.val.I σ, openingTripleGapDefect x.val.I σ)
    (x.val.I.n, singletonViolations x.val.I x.val.π, openingAdjacencyDefect x.val.I x.val.π,
      openingTripleGapDefect x.val.I x.val.π)
  rw [hs, openingAdjacencyDefect_eq_zero _ _ hAdj, openingAdjacencyDefect_eq_zero _ _ hAdj']
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ hgaplt))

private theorem Adjacent.gap_nil_of_nodup {α : Type*} {a b : α} (l g r : List α)
    (h : Adjacent a b (l ++ a :: (g ++ b :: r))) (hn : (l ++ a :: (g ++ b :: r)).Nodup) : g = [] := by
  induction l with
  | nil =>
    rcases adjacent_cons_iff.mp h with ⟨_, w, he⟩ | ht
    · cases g with
      | nil => rfl
      | cons y g =>
        have hy : y = b := (List.cons.inj he).1
        subst y
        have hh := (List.nodup_cons.mp hn).2
        exact ((List.nodup_cons.mp hh).1 (List.mem_append_right _ (by simp))).elim
    · exact ((List.nodup_cons.mp hn).1 ht.first_mem).elim
  | cons x l ih =>
    rcases adjacent_cons_iff.mp h with ⟨he, _, _⟩ | ht
    · subst x
      exact ((List.nodup_cons.mp hn).1 (List.mem_append_right _ (by simp))).elim
    · exact ih ht (List.nodup_cons.mp hn).2

private theorem rankFiber_cons_split {α : Type*} {q : ℕ} {t : List (α × ℕ)} {a : α} {w : List α}
    (h : rankFiber q t = a :: w) :
    ∃ u r, t = u ++ (a, q) :: r ∧ (∀ z ∈ u, z.2 ≠ q) ∧ rankFiber q r = w := by
  obtain ⟨u, z, r, h₁, h₂, h₃, h₄⟩ := List.filterMap_eq_cons_iff.mp h
  obtain ⟨b, k⟩ := z
  have hk : k = q := by by_contra h; simp [h] at h₃
  have hb : b = a := by simpa [hk] using h₃
  subst k b
  refine ⟨u, r, h₁, fun z hz he => ?_, h₄⟩
  have hh := h₂ z hz
  simp [he] at hh

/-- Convert the first three actual receipts into the cut of (iv). The
adjacent first two receipts are justified by (iii), not taken as an extra
premise about the incoming word. -/
theorem openingTripleAt_cut_data (x : NormalizationCandidate) (hiii : AdjacentOpeningPairs x)
    (q : ℕ) (a b c : Label x.I)
    (htrip : openingTripleAt q (taggedRun x.I.size [] (word x.I x.π)) = some (a, b, c)) :
    ∃ l g r : List (Label x.I), word x.I x.π = l ++ ([a, b] ++ g ++ [c]) ++ r ∧
      q = (runFrom [] (l.map x.I.size)).length ∧
      ∀ j : Fin x.I.n, x.π j = c → j.val = l.length + 2 + g.length := by
  let I := x.I
  let π := x.π
  let t := taggedRun I.size [] (word I π)
  have hex : ∃ w, rankFiber q t = a :: b :: c :: w := by
    change openingTripleAt q t = _ at htrip
    unfold openingTripleAt at htrip
    split at htrip
    next a' b' c' w he =>
      have hEq : (a', b', c') = (a, b, c) := Option.some.inj htrip
      cases hEq
      exact ⟨w, he⟩
    next => simp at htrip
  obtain ⟨w, hfiber⟩ := hex
  obtain ⟨u, t₁, h₁, hnone, hf₁⟩ := rankFiber_cons_split hfiber
  obtain ⟨m, t₂, h₂, _, hf₂⟩ := rankFiber_cons_split hf₁
  obtain ⟨G, v, h₃, _, _⟩ := rankFiber_cons_split hf₂
  have hp : openingPairAt q t = some (a, b) := by simp [openingPairAt, hfiber]
  have htape : t = u ++ (a, q) :: (m ++ (b, q) :: (G ++ (c, q) :: v)) := by rw [h₁, h₂, h₃]
  let l := u.map Prod.fst
  let g := G.map Prod.fst
  let r := v.map Prod.fst
  have hw₀ : word I π = l ++ a :: (m.map Prod.fst ++ b :: (g ++ c :: r)) := by
    simpa only [t, taggedRun_labels, List.map_append, List.map_cons, l, g, r] using
      congrArg (List.map Prod.fst) htape
  have hAdj := (hiii q a b hp).1
  change Adjacent a b (word I π) at hAdj
  rw [hw₀] at hAdj
  have hnd : (l ++ a :: (m.map Prod.fst ++ b :: (g ++ c :: r))).Nodup := hw₀ ▸ List.nodup_ofFn_ofInjective π.injective
  have hm : m.map Prod.fst = [] := Adjacent.gap_nil_of_nodup l _ (g ++ c :: r) hAdj hnd
  have hw : word I π = l ++ ([a, b] ++ g ++ [c]) ++ r := by simpa [hm, List.append_assoc] using hw₀
  let s := runFrom [] (l.map I.size)
  obtain ⟨htext, htail⟩ := taggedRun_split I.size [] (word I π) u _ h₁
  change taggedRun I.size [] l = u at htext
  have htail' := congrArg List.head? htail
  simp only [List.map_cons, taggedRun, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at htail'
  have hq : targetIndex s (I.size a) = q := htail'.2
  have hl : load s q = 0 := by
    have hh := untouched_load I.size [] l q (fun z hz => hnone z (htext ▸ hz))
    exact hh.trans (by simp [load])
  have hs : stateAfter I π l.length = s := by
    rw [stateAfter, hw₀, List.take_append_of_le_length le_rfl, List.take_length]
  have hqr : s.length ≤ q := by
    by_contra! hn
    have hpos := load_pos_of_lt I π l.length q (hs.symm ▸ hn)
    exact (ne_of_gt (hs ▸ hpos)) hl
  have hEq : q = s.length := by
    cases he : target s (I.size a) with
    | none => simpa [targetIndex, he] using hq.symm
    | some i =>
      have he' : i.val = q := by simpa [targetIndex, he] using hq
      have := i.isLt
      omega
  refine ⟨l, g, r, hw, hEq, fun j hj => ?_⟩
  let pre := l ++ [a, b] ++ g
  have hw' : word I π = pre ++ c :: r := by simp [hw, pre, List.append_assoc]
  have hlen : (word I π).length = I.n := by simp [word]
  have hk' : pre.length < (word I π).length := by rw [hw']; simp
  have hk : pre.length < I.n := by omega
  let k : Fin I.n := ⟨pre.length, hk⟩
  have hc : π k = c := by
    have he : (word I π)[k.val]'(by rw [hlen]; exact hk) = c := by
      simp [hw', k, List.getElem_append_right]
    simpa [word, List.getElem_ofFn] using he
  have hjk : j = k := π.injective (hj.trans hc.symm)
  rw [hjk]
  simp [k, pre]
  omega

/-- Source condition (iv) in fibre form. The no-opening interval ends at
the actual arrival of the third label `c`. -/
def AdjacentOpeningTriples (x : NormalizationCandidate) : Prop :=
  ∀ (q : ℕ) (a b c : Label x.I) (j : Fin x.I.n),
    openingTripleAt q (taggedRun x.I.size [] (word x.I x.π)) = some (a, b, c) →
    x.I.size a ≤ 1 / 2 → x.π j = c → (stateAfter x.I x.π j.val).length = q + 1 →
    (∃ l r, word x.I x.π = l ++ [a, b, c] ++ r) ∧
      x.assignment a ≠ x.assignment b ∧ x.assignment a ≠ x.assignment c ∧ x.assignment b ≠ x.assignment c

/-- All five Appendix C conditions on the same generic rational violation
of the frozen cap. The fourth-coordinate proof uses the actual triple-gap
potential rather than requiring the number of eligible defects to decrease. -/
theorem normalize_rational_violation_all_five
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x ∧
      AdjacentOpeningPairs x.val ∧ AdjacentOpeningTriples x.val := by
  obtain ⟨x, hx, hiii, hcuts⟩ := normalize_rational_violation_with_triple_cuts hex
  refine ⟨x, hx, hiii, fun q a b c j htrip ha hj hno => ?_⟩
  obtain ⟨l, g, r, hw, hq, hpos⟩ := openingTripleAt_cut_data x.val hiii q a b c htrip
  have hc := hcuts l g r a b c hw ha (hq ▸ htrip) (hpos j hj ▸ hq ▸ hno)
  obtain ⟨rfl, hac, hbc⟩ := hc
  have hp : openingPairAt q (taggedRun x.val.I.size [] (word x.val.I x.val.π)) = some (a, b) := by
    unfold openingTripleAt at htrip
    unfold openingPairAt
    split at htrip
    next a' b' c' w he =>
      have hEq : (a', b', c') = (a, b, c) := Option.some.inj htrip
      cases hEq
      simp [he]
    next => simp at htrip
  exact ⟨⟨l, r, by simpa using hw⟩, (hiii q a b hp).2, hac, hbc⟩

end BFAbsolute.DosaSgall
