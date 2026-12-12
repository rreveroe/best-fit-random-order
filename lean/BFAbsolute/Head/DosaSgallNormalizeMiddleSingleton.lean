import BFAbsolute.Head.DosaSgallNormalizeMiddleGeneric
import BFAbsolute.Head.DosaSgallNormalizeFirst

/-! The (iii) adjacency move also preserves the earlier singleton defect.
Exact ordered-fiber transport, not just load-multiset equality, is used. -/

namespace BFAbsolute.DosaSgall

open BFShared

/-- Moving a nonsingleton bit across a gap does not affect which singleton
bits have a later nonsingleton, because the old second receipt remains later. -/
private theorem badSingletonBits_postpone (u g v : List Bool) (hv : false ∈ v) :
    badSingletonBits (u ++ g ++ false :: v) = badSingletonBits (u ++ false :: (g ++ v)) := by
  have hinner : badSingletonBits (g ++ false :: v) = badSingletonBits (false :: (g ++ v)) := by
    induction g with
    | nil => rfl
    | cons c g ih =>
      have h₁ : false ∈ g ++ false :: v := List.mem_append_right _ (by simp)
      have h₂ : false ∈ g ++ v := List.mem_append_right _ hv
      have he : badSingletonBits (g ++ false :: v) = badSingletonBits (g ++ v) := by
        simpa [badSingletonBits] using ih
      simp [badSingletonBits, h₁, h₂, he]
  rw [List.append_assoc]
  induction u with
  | nil => exact hinner
  | cons c u ih =>
    have h₁ : false ∈ u ++ (g ++ false :: v) := List.mem_append_right _ (List.mem_append_right _ (by simp))
    have h₂ : false ∈ u ++ false :: (g ++ v) := List.mem_append_right _ (by simp)
    simp [badSingletonBits, h₁, h₂, ih]

private theorem rankFiber_length {α : Type*} (q : ℕ) (t : List (α × ℕ)) :
    (rankFiber q t).length = (t.map Prod.snd).count q := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨a, k⟩ := z
    by_cases h : k = q
    · subst k
      simp [rankFiber, ← ih]
    · simp [rankFiber, h, ← ih]

/-- Exact singleton-defect preservation on the spliced tape. Its suffix
starts with the second receipt of the postponed opener. -/
theorem singletonBits_postpone_eq {α : Type*} (e : Equiv.Perm ℕ) (q : ℕ) (a b : α)
    (u g v : List (α × ℕ)) (hgap : ∀ z ∈ g, z.2 ≠ q) :
    badSingletonBits (singletonBits
      (u.map (fun z => (z.1, e z.2)) ++ g.map (fun z => (z.1, e z.2)) ++
        (a, e q) :: ((b, q) :: v).map (fun z => (z.1, e z.2)))) =
    badSingletonBits (singletonBits (u ++ (a, q) :: (g ++ (b, q) :: v))) := by
  let V := (b, q) :: v
  let t := u ++ (a, q) :: (g ++ V)
  let F (z : α × ℕ) := (z.1, e z.2)
  let t' := u.map F ++ g.map F ++ (a, e q) :: V.map F
  let bit (z : α × ℕ) : Bool := decide ((rankFiber z.2 t).length = 1)
  have hbits : singletonBits t = u.map bit ++ bit (a, q) :: (g.map bit ++ V.map bit) := by
    simp [singletonBits, t, bit, rankFiber_length, List.map_append]
  have he : t' = (u ++ g ++ (a, q) :: V).map F := by simp [t', F]
  have hb' : singletonBits t' = u.map bit ++ g.map bit ++ bit (a, q) :: V.map bit := by
    have h : singletonBits t' = (u ++ g ++ (a, q) :: V).map bit := by
      unfold singletonBits
      conv_lhs => rw [he, List.map_map]
      apply List.map_congr_left
      intro z _
      change decide ((((u ++ g ++ (a, q) :: V).map F).map Prod.snd).count (e z.2) = 1) =
        decide ((rankFiber z.2 t).length = 1)
      rw [← he, ← rankFiber_length]
      have hf : rankFiber (e z.2) t' = rankFiber z.2 t := rankFiber_postpone e z.2 q a u g V hgap
      rw [hf]
    simpa only [List.map_append, List.map_cons] using h
  have htwo : 2 ≤ (rankFiber q t).length := by
    simp [t, V, rankFiber, List.filterMap_append]
    omega
  have hfa : bit (a, q) = false := by simp [bit, show (rankFiber q t).length ≠ 1 by omega]
  have hfb : bit (b, q) = false := hfa
  have hv : false ∈ V.map bit := by simp [V, hfb]
  change badSingletonBits (singletonBits t') = badSingletonBits (singletonBits t)
  rw [hbits, hb', hfa]
  exact badSingletonBits_postpone _ _ _ hv

/-- The actual generic (iii) move preserves the number of singleton labels
before the final nonsingleton. This applies to any order spelling the
postponed word, so it also applies to the order returned by the defect step. -/
theorem singletonViolations_of_postpone_generic (I : Instance) (π σ : Order I) (hn : DistinctSubsetSums I)
    (l g r : List (Label I)) (a b : Label I)
    (hπ : word I π = l ++ a :: (g ++ b :: r)) (hσ : word I σ = l ++ g ++ a :: b :: r)
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)) (I.size b) =
      (runFrom [] (l.map I.size)).length) :
    singletonViolations I σ = singletonViolations I π := by
  obtain ⟨href, htie⟩ := generic_opening_gap_cut I π hn l g r a b hπ h₁ hgap
  let s := runFrom [] (l.map I.size)
  let T := runFrom (s ++ [I.size a]) (g.map I.size)
  let u := taggedRun I.size [] l
  let G := taggedRun I.size (s ++ [I.size a]) g
  let v := taggedRun I.size (step T (I.size b)) r
  obtain ⟨hi, htrace, _⟩ := postpone_tagged_gap_and_suffix I.size s a g (b :: r)
    (I.size_pos a) hgap href htie
  have hiT : s.length < T.length := hi
  let e := postponeRank s.length (T.length - 1) (by omega)
  have hs : step s (I.size a) = s ++ [I.size a] := by simp [step, s, h₁]
  have htail : taggedRun I.size T (b :: r) = (b, s.length) :: v := by
    change (b, targetIndex T (I.size b)) :: v = _
    rw [h₂]
  have ho : taggedRun I.size [] (word I π) = u ++ (a, s.length) :: (G ++ (b, s.length) :: v) := by
    rw [hπ, taggedRun_append]
    change u ++ (a, targetIndex s (I.size a)) :: taggedRun I.size (step s (I.size a)) (g ++ b :: r) = _
    rw [hs, taggedRun_append, htail]
    simp [targetIndex, s, h₁, G]
  have hu : u.map (fun z => (z.1, e z.2)) = u := by
    conv_rhs => rw [← List.map_id (l := u)]
    apply List.map_congr_left
    intro z hz
    change (z.1, e z.2) = z
    have hz' : z.2 < s.length := taggedRun_index_lt I.size [] l hz
    have he : e z.2 = z.2 := by
      change (if z.2 = s.length then T.length - 1 else if s.length < z.2 ∧ z.2 ≤ T.length - 1 then
        z.2 - 1 else z.2) = z.2
      simp [show z.2 ≠ s.length by omega, show ¬ s.length < z.2 by omega]
    rw [he]
  have hnew : taggedRun I.size [] (word I σ) = u.map (fun z => (z.1, e z.2)) ++
      G.map (fun z => (z.1, e z.2)) ++ (a, e s.length) :: ((b, s.length) :: v).map (fun z => (z.1, e z.2)) := by
    have hw : word I σ = l ++ (g ++ a :: b :: r) := by rw [hσ, List.append_assoc]
    rw [hw, taggedRun_append]
    change u ++ taggedRun I.size s (g ++ a :: b :: r) = _
    rw [hu, List.append_assoc, ← htail]
    exact congrArg (fun t => u ++ t) htrace
  rw [singletonViolations, singletonViolations, hnew, ho]
  exact singletonBits_postpone_eq e s.length a b u G v hgap

/-- A real generic (iii) reduction with all earlier lexicographic components
unchanged: same instance, same singleton defects, lower adjacency defects. -/
theorem reorder_opening_pair_preserves_singletons (I : Instance) (π : Order I) (hn : DistinctSubsetSums I)
    (l g r : List (Label I)) (a b : Label I) (hw : word I π = l ++ a :: (g ++ b :: r))
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)) (I.size b) =
      (runFrom [] (l.map I.size)).length)
    (hbad : ¬ Adjacent a b (word I π)) :
    ∃ σ : Order I, word I σ = l ++ g ++ a :: b :: r ∧ bins I σ = bins I π ∧
      singletonViolations I σ = singletonViolations I π ∧
      openingAdjacencyDefect I σ < openingAdjacencyDefect I π := by
  obtain ⟨σ, hσ, hc, hd⟩ := reorder_opening_pair_generic I π hn l g r a b hw h₁ hgap h₂ hbad
  exact ⟨σ, hσ, hc, singletonViolations_of_postpone_generic I π σ hn l g r a b hw hσ h₁ hgap h₂, hd⟩

end BFAbsolute.DosaSgall
