import BFAbsolute.Head.DosaSgallNormalizeFirstGeneric
import BFAbsolute.Head.DosaSgallNormalizeMiddleSingleton

/-! Simultaneous Appendix C conditions (i), (ii), (iii), and (v). -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

private theorem rankFiber_pair_split {α : Type*} {q : ℕ} {t : List (α × ℕ)} {a b : α}
    (h : openingPairAt q t = some (a, b)) :
    ∃ u g v, t = u ++ (a, q) :: (g ++ (b, q) :: v) ∧
      (∀ z ∈ u, z.2 ≠ q) ∧ (∀ z ∈ g, z.2 ≠ q) := by
  have ht : ∃ w, rankFiber q t = a :: b :: w := by
    unfold openingPairAt at h
    cases hw : rankFiber q t with
    | nil => simp [hw] at h
    | cons a' w =>
      cases w with
      | nil => simp [hw] at h
      | cons b' w =>
        have he : (a', b') = (a, b) := by simpa [hw] using h
        cases he
        exact ⟨w, rfl⟩
  obtain ⟨w, hw⟩ := ht
  let F (z : α × ℕ) := if z.2 = q then some z.1 else none
  change t.filterMap F = a :: b :: w at hw
  obtain ⟨u, a', t', he, hu, ha, ht'⟩ := List.filterMap_eq_cons_iff.mp hw
  obtain ⟨g, b', v, he', hg, hb, _⟩ := List.filterMap_eq_cons_iff.mp ht'
  have hhit (z : α × ℕ) (x : α) (hz : F z = some x) : z = (x, q) := by
    obtain ⟨y, k⟩ := z
    by_cases hk : k = q
    · simp [F, hk] at hz
      simp [hk, hz]
    · simp [F, hk] at hz
  have hmiss (z : α × ℕ) (hz : F z = none) : z.2 ≠ q := by
    intro he
    simp [F, he] at hz
  exact ⟨u, g, v, by rw [he, he', hhit _ _ ha, hhit _ _ hb],
    fun z hz => hmiss z (hu z hz), fun z hz => hmiss z (hg z hz)⟩

theorem taggedRun_split {α : Type*} (size : α → ℝ) (s : State) (w : List α)
    (u v : List (α × ℕ)) (h : taggedRun size s w = u ++ v) :
    taggedRun size s (u.map Prod.fst) = u ∧
      taggedRun size (runFrom s ((u.map Prod.fst).map size)) (v.map Prod.fst) = v := by
  have hw : w = u.map Prod.fst ++ v.map Prod.fst := by
    simpa only [taggedRun_labels, List.map_append] using congrArg (List.map Prod.fst) h
  rw [hw, taggedRun_append] at h
  exact List.append_inj h (by simp)

/-- The first-pair descriptor extracted from the actual tape gives exactly
an opener, a gap without another receipt to its bin, and its second receipt. -/
theorem openingPairAt_gap_data (I : Instance) (π : Order I) (q : ℕ) (a b : Label I)
    (h : openingPairAt q (taggedRun I.size [] (word I π)) = some (a, b)) :
    ∃ l g r : List (Label I), word I π = l ++ a :: (g ++ b :: r) ∧
      target (runFrom [] (l.map I.size)) (I.size a) = none ∧
      (∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
        z.2 ≠ (runFrom [] (l.map I.size)).length) ∧
      targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)) (I.size b) =
        (runFrom [] (l.map I.size)).length := by
  obtain ⟨u, G, v, ht, hu, hG⟩ := rankFiber_pair_split h
  let l := u.map Prod.fst
  let g := G.map Prod.fst
  let r := v.map Prod.fst
  let s := runFrom [] (l.map I.size)
  have hw : word I π = l ++ a :: (g ++ b :: r) := by
    simpa only [taggedRun_labels, List.map_append, List.map_cons, l, g, r] using
      congrArg (List.map Prod.fst) ht
  obtain ⟨htext, htail⟩ := taggedRun_split I.size [] (word I π) u _ ht
  change taggedRun I.size [] l = u at htext
  have htail' : taggedRun I.size s (a :: (g ++ b :: r)) = (a, q) :: (G ++ (b, q) :: v) := by
    simpa only [List.map_append, List.map_cons, l, g, r, s] using htail
  change (a, targetIndex s (I.size a)) :: taggedRun I.size (step s (I.size a)) (g ++ b :: r) = _ at htail'
  have hq : targetIndex s (I.size a) = q := congrArg Prod.snd (List.cons.inj htail').1
  have hbl : load s q = 0 := by
    have hm := untouched_load I.size [] l q (fun z hz => hu z (htext ▸ hz))
    exact hm.trans (by simp [load])
  have hlen : s.length ≤ q := by
    by_contra! hlt
    have hEq : stateAfter I π l.length = s := by
      rw [stateAfter, hw, List.take_append_of_le_length le_rfl, List.take_length]
    have hpos := load_pos_of_lt I π l.length q (hEq.symm ▸ hlt)
    exact (ne_of_gt (hEq ▸ hpos)) hbl
  have h₁ : target s (I.size a) = none := by
    cases he : target s (I.size a) with
    | none => rfl
    | some j =>
      have hj : j.val = q := by simpa [targetIndex, he] using hq
      have := j.isLt
      omega
  have heq : q = s.length := by simpa [targetIndex, h₁] using hq.symm
  have hs : step s (I.size a) = s ++ [I.size a] := by simp [step, h₁]
  have hremain := (List.cons.inj htail').2
  rw [hs] at hremain
  obtain ⟨hg, hl⟩ := taggedRun_split I.size (s ++ [I.size a]) (g ++ b :: r) G _ hremain
  change taggedRun I.size (s ++ [I.size a]) g = G at hg
  have hl' : taggedRun I.size (runFrom (s ++ [I.size a]) (g.map I.size)) (b :: r) = (b, q) :: v := by
    simpa only [g, r, List.map_cons] using hl
  refine ⟨l, g, r, hw, h₁, fun z hz => ?_, ?_⟩
  · have hz' := hG z (hg ▸ hz)
    rwa [heq] at hz'
  · exact (congrArg Prod.snd (List.cons.inj hl').1).trans heq

/-- Condition (iii) on the same actual BF word and selected optimum as the
other Appendix C conditions. -/
def AdjacentOpeningPairs (x : NormalizationCandidate) : Prop :=
  ∀ (q : ℕ) (a b : Label x.I), openingPairAt q (taggedRun x.I.size [] (word x.I x.π)) = some (a, b) →
    Adjacent a b (word x.I x.π) ∧ x.assignment a ≠ x.assignment b

/-- A generic prefix-minimal violation cannot have a co-row opening pair.
A shorter rational merge witness can be made generic at the same length. -/
theorem prefix_minimal_opening_rows_ne (x : GenericNormalizationCandidate)
    (hx : GenericNormalizationPrefixMinimal x) (q : ℕ) (a b : Label x.val.I)
    (h : openingPairAt q (taggedRun x.val.I.size [] (word x.val.I x.val.π)) = some (a, b)) :
    x.val.assignment a ≠ x.val.assignment b := by
  intro he
  obtain ⟨l, g, r, hw, h₁, hg, h₂⟩ := openingPairAt_gap_data x.val.I x.val.π q a b h
  obtain ⟨J, σ, hJrat, _, _, hlt, hJbad⟩ := normalize_opening_pair_with_gap x.val.I x.val.π
    x.val.rational x.val.violates x.val.assignment x.val.feasible l g r a b
    (by simpa [List.append_assoc] using hw) he h₁ hg h₂
  obtain ⟨K, τ, hn, hKrat, hKg, ho, hc, _⟩ := rational_generic_trace J σ hJrat
  have hb : ¬ bins K τ ≤ (17 * opt K) / 10 := by
    intro hcap
    exact hJbad (hc ▸ hcap.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 ho)))
  obtain ⟨p, hp⟩ := (opt_spec K).2.1
  let y : GenericNormalizationCandidate := ⟨⟨K, τ, p, hp, hKrat, hb⟩, hKg⟩
  have hshort : y.val.I.n < x.val.I.n := hn.symm.trans_lt hlt
  exact (not_lt_of_ge (hx.items y)) hshort

/-- The actual simultaneous conditions (i), (ii), (iii), and (v) for a
generic violation. The trailing coordinate remains available for (iv). -/
theorem exists_generic_normalized_i_ii_iii_v (hex : Nonempty GenericNormalizationCandidate)
    (tripleDefects : NormalizationCandidate → ℕ) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x ∧ AdjacentOpeningPairs x.val ∧
      ¬ GenericNormalizationDownstep (fun c => openingAdjacencyDefect c.I c.π) tripleDefects x := by
  obtain ⟨x, hx, hmin⟩ := exists_generic_normalization_prefixState_lex_minimal hex
    (fun c => openingAdjacencyDefect c.I c.π) tripleDefects
  refine ⟨x, hx, ?_, hmin⟩
  intro q a b h
  refine ⟨?_, prefix_minimal_opening_rows_ne x hx.minimal q a b h⟩
  by_contra hbad
  obtain ⟨l, g, r, hw, h₁, hg, h₂⟩ := openingPairAt_gap_data x.val.I x.val.π q a b h
  obtain ⟨σ, _, hc, hs, hd⟩ := reorder_opening_pair_preserves_singletons x.val.I x.val.π x.property
    l g r a b hw h₁ hg h₂ hbad
  have hviol : ¬ bins x.val.I σ ≤ (17 * opt x.val.I) / 10 := by
    rw [hc]
    exact x.val.violates
  let y : GenericNormalizationCandidate :=
    ⟨⟨x.val.I, σ, x.val.assignment, x.val.feasible, x.val.rational, hviol⟩, x.property⟩
  apply hmin
  refine ⟨y, ?_⟩
  change NormalizationLess
    (x.val.I.n, singletonViolations x.val.I σ, openingAdjacencyDefect x.val.I σ, tripleDefects y.val)
    (x.val.I.n, singletonViolations x.val.I x.val.π, openingAdjacencyDefect x.val.I x.val.π, tripleDefects x.val)
  rw [hs]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hd))

/-- Start the simultaneous reduction directly from a rational violation of
exactly the frozen cap. The strict-model bridge preserves the existence of a
violation; the four checked conditions hold on the single returned candidate. -/
theorem normalize_rational_violation_i_ii_iii_v
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10)
    (tripleDefects : NormalizationCandidate → ℕ) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x ∧ AdjacentOpeningPairs x.val ∧
      ¬ GenericNormalizationDownstep (fun c => openingAdjacencyDefect c.I c.π) tripleDefects x :=
  exists_generic_normalized_i_ii_iii_v (nonempty_genericNormalizationCandidate hex) tripleDefects

end BFAbsolute.DosaSgall
