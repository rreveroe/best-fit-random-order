import BFAbsolute.Head.DosaSgallNormalizeMiddleJoint

/-! Fourth-coordinate potential for the Appendix C (iv) move. We count
intervening arrivals with multiplicity, including for triples currently
separated by a later opening. Eligibility itself can change at a move. -/

namespace BFAbsolute.DosaSgall

open BFShared
open scoped BigOperators

/-- Number of receipts to rank `q` on a tape. -/
def rankCount {α : Type*} (q : ℕ) (t : List (α × ℕ)) : ℕ := (t.map Prod.snd).count q

/-- Count foreign arrivals while exactly two receipts of this rank have
been read, starting with `n` receipts already read. -/
def tripleGapFrom {α : Type*} (q : ℕ) : ℕ → List (α × ℕ) → ℕ
  | _, [] => 0
  | n, z :: t => if z.2 = q then tripleGapFrom q (n + 1) t
      else (if n = 2 then 1 else 0) + tripleGapFrom q n t

private theorem rankCount_cons {α : Type*} (q : ℕ) (z : α × ℕ) (t : List (α × ℕ)) :
    rankCount q (z :: t) = rankCount q t + if z.2 = q then 1 else 0 := by
  by_cases h : z.2 = q <;> simp [rankCount, h]

private theorem rankCount_append {α : Type*} (q : ℕ) (u v : List (α × ℕ)) :
    rankCount q (u ++ v) = rankCount q u + rankCount q v := by
  simp [rankCount, List.count_append]

private theorem tripleGap_append {α : Type*} (q n : ℕ) (u v : List (α × ℕ)) :
    tripleGapFrom q n (u ++ v) = tripleGapFrom q n u + tripleGapFrom q (n + rankCount q u) v := by
  induction u generalizing n with
  | nil => simp [tripleGapFrom, rankCount]
  | cons z u ih =>
    rw [List.cons_append, tripleGapFrom, tripleGapFrom, rankCount_cons]
    by_cases h : z.2 = q
    · simp only [if_pos h, ih]
      congr 2
      omega
    · simp [h, ih, Nat.add_assoc]

private theorem rankCount_zero_of_no_hit {α : Type*} (q : ℕ) (u : List (α × ℕ))
    (h : ∀ z ∈ u, z.2 ≠ q) : rankCount q u = 0 := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    rw [rankCount_cons, if_neg (h z (by simp)), ih (fun a ha => h a (by simp [ha]))]

private theorem gap_no_hit {α : Type*} (q n : ℕ) (u : List (α × ℕ))
    (h : ∀ z ∈ u, z.2 ≠ q) : tripleGapFrom q n u = if n = 2 then u.length else 0 := by
  induction u with
  | nil => simp [tripleGapFrom]
  | cons z u ih =>
    rw [tripleGapFrom, if_neg (h z (by simp)), ih (fun a ha => h a (by simp [ha]))]
    split <;> simp_all [Nat.add_comm]

/-- An actual bin's contribution is the number of arrivals between its
second and third receipts. A bin with fewer than three receipts contributes
zero; the intervening arrivals are counted whether or not a new bin opens. -/
def tripleGapCharge {α : Type*} (q : ℕ) (t : List (α × ℕ)) : ℕ :=
  if 3 ≤ rankCount q t then tripleGapFrom q 0 t else 0

/-- A fourth-coordinate potential on the actual labelled BF trace. -/
noncomputable def openingTripleGapDefect (I : Instance) (π : Order I) : ℕ :=
  ∑ q ∈ Finset.range (bins I π), tripleGapCharge q (taggedRun I.size [] (word I π))

private theorem rankCount_pair_move {α : Type*} (q r : ℕ) (u g v : List (α × ℕ)) (a b : α) :
    rankCount r (u ++ g ++ (a, q) :: (b, q) :: v) = rankCount r (u ++ (a, q) :: (b, q) :: (g ++ v)) := by
  simp only [rankCount_append, rankCount_cons]
  omega

/-- Other ranks' gaps cannot increase. If a rank is touched in the gap,
its first two receipts must already be before the pair; otherwise a move
could cross that rank's second receipt and increase its gap. -/
theorem tripleGap_pair_move_le_of_other {α : Type*} (q r : ℕ) (u g v : List (α × ℕ)) (a b : α)
    (hne : r ≠ q) (hprior : 2 ≤ rankCount r u ∨ rankCount r g = 0) :
    tripleGapCharge r (u ++ g ++ (a, q) :: (b, q) :: v) ≤
      tripleGapCharge r (u ++ (a, q) :: (b, q) :: (g ++ v)) := by
  have hc := rankCount_pair_move q r u g v a b
  unfold tripleGapCharge
  rw [hc]
  split
  · simp only [tripleGap_append, rankCount_append, tripleGapFrom, if_neg (Ne.symm hne)]
    by_cases ha : rankCount r u + rankCount r g = 2
    · have hb : rankCount r u = 2 := by rcases hprior with h | h <;> omega
      have hz : rankCount r g = 0 := by omega
      simp [hb, hz]
      omega
    · simp [ha]
      omega
  · rfl

/-- The moved bin's gap is entirely eliminated, so its charged defect
strictly decreases whenever the gap is nonempty. -/
theorem tripleGap_pair_move_lt_of_target {α : Type*} (q : ℕ) (u g v : List (α × ℕ)) (a b c : α)
    (hu : ∀ z ∈ u, z.2 ≠ q) (hg : ∀ z ∈ g, z.2 ≠ q) (hne : g ≠ []) :
    tripleGapCharge q (u ++ g ++ (a, q) :: (b, q) :: (c, q) :: v) <
      tripleGapCharge q (u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)) := by
  have hu' := rankCount_zero_of_no_hit q u hu
  have hg' := rankCount_zero_of_no_hit q g hg
  have hlen : 0 < g.length := List.length_pos_iff.mpr hne
  have hhit : 3 ≤ rankCount q (u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)) := by
    simp [rankCount_append, rankCount_cons, hu', hg']
  have hc := rankCount_pair_move q q u g ((c, q) :: v) a b
  unfold tripleGapCharge
  rw [hc]
  simp only [if_pos hhit]
  simp [tripleGap_append, hu', hg', tripleGapFrom, gap_no_hit q 0 u hu,
    gap_no_hit q 0 g hg, gap_no_hit q 2 g hg, hlen]

/-- Strict fourth-coordinate decrease for an exact rank-preserving tape
splice, under the earlier-pair condition for each rank touched in the gap. -/
theorem tripleGapDefect_pair_move_lt {α : Type*} (n q : ℕ) (u g v : List (α × ℕ)) (a b c : α)
    (hq : q < n) (hu : ∀ z ∈ u, z.2 ≠ q) (hg : ∀ z ∈ g, z.2 ≠ q) (hne : g ≠ [])
    (hprior : ∀ r < n, r ≠ q → 2 ≤ rankCount r u ∨ rankCount r g = 0) :
    (∑ r ∈ Finset.range n, tripleGapCharge r (u ++ g ++ (a, q) :: (b, q) :: (c, q) :: v)) <
      ∑ r ∈ Finset.range n, tripleGapCharge r (u ++ (a, q) :: (b, q) :: (g ++ (c, q) :: v)) := by
  have ht := tripleGap_pair_move_lt_of_target q u g v a b c hu hg hne
  refine Finset.sum_lt_sum (fun r hr => ?_) ⟨q, Finset.mem_range.mpr hq, ht⟩
  by_cases he : r = q
  · simpa [he] using ht.le
  · exact tripleGap_pair_move_le_of_other q r u g ((c, q) :: v) a b he
      (hprior r (Finset.mem_range.mp hr) he)

theorem Adjacent.first_mem {α : Type*} {x y : α} {l : List α} (h : Adjacent x y l) : x ∈ l := by
  induction h with
  | here => simp
  | there _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem Adjacent.second_mem_prefix_or_boundary {α : Type*} {x y z : α} (u v : List α)
    (h : Adjacent x y (u ++ z :: v)) (hx : x ∉ z :: v) : y ∈ u ∨ y = z := by
  induction u with
  | nil => exact (hx h.first_mem).elim
  | cons a u ih =>
    rcases adjacent_cons_iff.mp h with ⟨_, w, he⟩ | hh
    · cases u with
      | nil => exact Or.inr (List.cons.inj he).1.symm
      | cons b u => exact Or.inl (by simp [(List.cons.inj he).1])
    · exact (ih hh).imp (List.mem_cons_of_mem _) id

private theorem rankCount_eq_fiber_length {α : Type*} (k : ℕ) (l : List (α × ℕ)) :
    rankCount k l = (rankFiber k l).length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨a, j⟩ := z
    by_cases h : j = k
    · subst j; simp [rankFiber, rankCount_cons, ih]
    · simp [rankFiber, rankCount_cons, h, ih]

private theorem mem_fiber_map {α : Type*} (k : ℕ) (t : List (α × ℕ)) (a : α)
    (h : a ∈ rankFiber k t) : a ∈ t.map Prod.fst := by
  obtain ⟨z, hz, hf⟩ := List.mem_filterMap.mp h
  by_cases he : z.2 = k
  · exact List.mem_map.mpr ⟨z, hz, by simpa [he] using hf⟩
  · simp [he] at hf

/-- Actual (iii) adjacency ensures that any old rank touched during the
no-opening gap already has two receipts before the moved pair. Existence of
an old receipt whenever that rank occurs in the gap is explicit here. -/
theorem gap_prior_counts_of_opening_adjacency {α : Type*} [Fintype α] [DecidableEq α]
    (q k : ℕ) (a b : α) (u g v : List (α × ℕ)) (hne : k ≠ q)
    (hprev : 0 < rankCount k g → 0 < rankCount k u)
    (hn : ((u ++ (a, q) :: (b, q) :: (g ++ v)).map Prod.fst).Nodup)
    (hAdj : ∀ p ∈ openingPairs (u ++ (a, q) :: (b, q) :: (g ++ v)),
      Adjacent p.1 p.2 ((u ++ (a, q) :: (b, q) :: (g ++ v)).map Prod.fst)) :
    2 ≤ rankCount k u ∨ rankCount k g = 0 := by
  classical
  by_cases hzero : rankCount k g = 0
  · exact Or.inr hzero
  left
  by_contra! hlt
  have huLen : (rankFiber k u).length = 1 := by
    have h := hprev (by omega)
    rw [← rankCount_eq_fiber_length]
    omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp huLen
  have hnG : rankFiber k g ≠ [] := by
    intro he
    apply hzero
    rw [rankCount_eq_fiber_length, he]
    rfl
  obtain ⟨y, w, hy⟩ := List.exists_cons_of_ne_nil hnG
  have hp : openingPairAt k (u ++ (a, q) :: (b, q) :: (g ++ v)) = some (x, y) := by
    unfold openingPairAt rankFiber at *
    simp only [List.filterMap_append, List.filterMap_cons, if_neg (Ne.symm hne), hx, hy, List.cons_append, List.nil_append]
  have hm : (x, y) ∈ openingPairs (u ++ (a, q) :: (b, q) :: (g ++ v)) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hp⟩
  have h := hAdj _ hm
  simp only [List.map_append, List.map_cons] at h hn
  have hxu : x ∈ u.map Prod.fst := mem_fiber_map k u x (by simp [hx])
  have hyg : y ∈ g.map Prod.fst := mem_fiber_map k g y (by simp [hy])
  have hd := List.disjoint_of_nodup_append hn
  have hnx : x ∉ a :: b :: (g.map Prod.fst ++ v.map Prod.fst) := hd hxu
  rcases Adjacent.second_mem_prefix_or_boundary (u.map Prod.fst) (b :: (g.map Prod.fst ++ v.map Prod.fst)) h hnx with hyu | hya
  · exact hd hyu (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hyg)))
  · subst y
    have ht := hn.of_append_right
    exact (List.nodup_cons.mp ht).1 (List.mem_cons_of_mem _ (List.mem_append_left _ hyg))

end BFAbsolute.DosaSgall
