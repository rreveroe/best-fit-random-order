import BFAbsolute.Head.DosaSgallNormalizeMiddleTie
import BFAbsolute.Head.DosaSgallPerturbGroups

/-! The generic subset-sum model supplies the no-tie hypothesis of the
Appendix C (iii) reordering on the actual labelled BF trace. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- Each existing BF load is the sum of a distinct, nonempty set of labels.
Generic distinct subset sums therefore imply that no actual prefix ties. -/
theorem stateAfter_nodup_of_distinctSubsetSums (I : Instance) (π : Order I) (h : DistinctSubsetSums I)
    (t : ℕ) (ht : t ≤ I.n) : (stateAfter I π t).Nodup := by
  classical
  apply List.nodup_iff_injective_get.mpr
  intro i j he
  let A (b : Fin (stateAfter I π t).length) : Finset (Label I) :=
    (receipts I π b.val t).map π.toEmbedding
  have hA (b : Fin (stateAfter I π t).length) :
      (∑ a ∈ A b, I.size a) = (stateAfter I π t).get b := by
    dsimp only [A]
    rw [Finset.sum_map]
    change (∑ x ∈ receipts I π b.val t, I.size (π x)) = _
    rw [← load_eq_sum_receipts I π b.val t ht, load_eq_get]
  have hEq : A i = A j := h ((hA i).trans (he.trans (hA j).symm))
  have hn : (receipts I π i.val t).Nonempty := by
    by_contra hh
    have hpos := load_pos_of_lt I π t i.val i.isLt
    rw [load_eq_sum_receipts I π i.val t ht, Finset.not_nonempty_iff_eq_empty.mp hh,
      Finset.sum_empty] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨k, hk⟩ := hn
  have hki : π k ∈ A i := Finset.mem_map.mpr ⟨k, hk, rfl⟩
  obtain ⟨k', hk', he'⟩ := Finset.mem_map.mp (hEq ▸ hki)
  have heq : k' = k := π.injective he'
  subst k'
  exact Fin.ext ((mem_receipts.mp hk).2.trans (mem_receipts.mp hk').2.symm)

private theorem tieFreeSuffix_of_prefixes {α : Type*} (size : α → ℝ) (s : State) (w : List α)
    (h : ∀ t, t < w.length → (runFrom s ((w.take t).map size)).Nodup) : TieFreeSuffix size s w := by
  induction w generalizing s with
  | nil => exact trivial
  | cons a w ih =>
    refine ⟨h 0 (by simp), ih (step s (size a)) ?_⟩
    intro t ht
    exact h (t + 1) (by simpa using ht)

/-- Split an actual input word at a prefix. Every pre-arrival state of the
remaining suffix is tie-free on a distinct-subset-sum instance. -/
theorem tieFree_actual_suffix (I : Instance) (π : Order I) (h : DistinctSubsetSums I)
    (u v : List (Label I)) (hw : word I π = u ++ v) :
    TieFreeSuffix I.size (runFrom [] (u.map I.size)) v := by
  apply tieFreeSuffix_of_prefixes
  intro t ht
  have hn : u.length + t ≤ I.n := by
    have he := congrArg List.length hw
    simp only [word, List.length_ofFn, List.length_append] at he
    omega
  have he : stateAfter I π (u.length + t) =
      runFrom (runFrom [] (u.map I.size)) ((v.take t).map I.size) := by
    rw [stateAfter, hw, List.take_length_add_append, List.map_append, runFrom_append]
  rw [← he]
  exact stateAfter_nodup_of_distinctSubsetSums I π h _ hn

/-- Actual cut refusal and suffix no-ties for the generic opening-gap splice. -/
theorem generic_opening_gap_cut (I : Instance) (π : Order I) (hgen : DistinctSubsetSums I)
    (l g r : List (Label I)) (a b : Label I) (hw : word I π = l ++ a :: (g ++ b :: r))
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    : let s := runFrom [] (l.map I.size)
      let T := runFrom (s ++ [I.size a]) (g.map I.size)
      (∀ k : Fin T.length, k.val ≠ s.length → 1 < T.get k + I.size a) ∧
        TieFreeSuffix I.size T (b :: r) := by
  dsimp only
  let s := runFrom [] (l.map I.size)
  let T := runFrom (s ++ [I.size a]) (g.map I.size)
  let u := l ++ a :: g
  have hw' : word I π = u ++ b :: r := by rw [hw]; simp [u, List.append_assoc]
  have hs : step s (I.size a) = s ++ [I.size a] := by simp [step, s, h₁]
  have hT : runFrom [] (u.map I.size) = T := by
    simp only [u, List.map_append, runFrom_append, List.map_cons]
    change runFrom (step s (I.size a)) (g.map I.size) = T
    rw [hs]
  have ht : stateAfter I π u.length = T := by
    rw [stateAfter, hw', List.take_append_of_le_length le_rfl, List.take_length, hT]
  have hu : u.length ≤ I.n := by
    have he := congrArg List.length hw'
    simp only [word, List.length_ofFn, List.length_append, List.length_cons] at he
    omega
  have htie := tieFree_actual_suffix I π hgen u (b :: r) hw'
  rw [hT] at htie
  have hload := (replay_opening_gap I.size s (I.size a) g hgap).2
  have heidx : s.length < T.length := by
    by_contra! hn
    change load T s.length = I.size a at hload
    rw [load_eq_zero_of_ge _ hn] at hload
    exact (ne_of_lt (I.size_pos _)) hload
  let i : Fin T.length := ⟨s.length, heidx⟩
  have hget : T.get i = I.size a := by
    change load T i.val = I.size a at hload
    rwa [load_eq_get] at hload
  have href (k : Fin T.length) (hk : k.val ≠ s.length) : 1 < T.get k + I.size a := by
    have aux (V : State) (hEq : V = T)
        (hpair : ∀ a b : Fin V.length, a ≠ b → 1 < V.get a + V.get b) :
        1 < T.get k + T.get i := by
      subst V
      exact hpair k i (fun h => hk (congrArg Fin.val h))
    have hh := aux _ ht (pair_load_gt_one I π u.length hu)
    rwa [hget] at hh
  exact ⟨href, htie⟩

/-- On a generic instance, condition (iii)'s adjacency move can use the
actual BF trace without hypothesizing no ties or old-bin refusal at the cut.
The true optimum is unchanged (only the order changes), and the adjacency
defect strictly decreases. Earlier defect components are separate. -/
theorem reorder_opening_pair_generic (I : Instance) (π : Order I) (hgen : DistinctSubsetSums I)
    (l g r : List (Label I)) (a b : Label I) (hw : word I π = l ++ a :: (g ++ b :: r))
    (h₁ : target (runFrom [] (l.map I.size)) (I.size a) = none)
    (hgap : ∀ z ∈ taggedRun I.size (runFrom [] (l.map I.size) ++ [I.size a]) g,
      z.2 ≠ (runFrom [] (l.map I.size)).length)
    (h₂ : targetIndex (runFrom (runFrom [] (l.map I.size) ++ [I.size a]) (g.map I.size)) (I.size b) =
      (runFrom [] (l.map I.size)).length)
    (hbad : ¬ Adjacent a b (word I π)) :
    ∃ σ : Order I, word I σ = l ++ g ++ a :: b :: r ∧ bins I σ = bins I π ∧
      openingAdjacencyDefect I σ < openingAdjacencyDefect I π := by
  obtain ⟨href, htie⟩ := generic_opening_gap_cut I π hgen l g r a b hw h₁ hgap
  exact reorder_opening_pair_no_ties I π l g r a b hw h₁ hgap h₂ href htie hbad

end BFAbsolute.DosaSgall
