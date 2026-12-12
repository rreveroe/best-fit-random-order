import BFAsymptotic.WarmClockSchedule

namespace BFAsymptotic.WarmClock
open scoped Classical

variable {A : Type*}

/-- The LS comparison can use any ordinary L release, including slots
which will later have to be deleted from the physical pruning. -/
def LargeRelease (I : Input A) (b : Clock I) : Prop :=
  ∃ a, I.action b = .regular a ∧ 1/2 < I.size a

private theorem release_pair_disjoint {I : Input A} {b : Clock I} (h : LargeRelease I b) : ¬ PairBirth I b := by
  rintro ⟨a,j,z,hs,hj,hz,ht⟩
  obtain ⟨a',ha',hl⟩ := h
  have he := Action.regular.inj (hs.1.symm.trans ha')
  subst a'
  exact (not_lt_of_ge hs.2) hl

/-- Distinct release and demand clocks within one trial interface. The
original input's distinct-label property converts matching demand clocks
into distinct retained demand labels. -/
def NoReuse (I : Input A) (m : Finset (Clock I × Clock I)) : Prop :=
  (∀ b u v, (b,u) ∈ m → (b,v) ∈ m → u = v) ∧
  (∀ b c v, (b,v) ∈ m → (c,v) ∈ m → b = c)

/-- Union LS and the unpolluted SS comparison edges in the same clock.
The demand-side reservation is applied before the union, and LS/SS
supplies use disjoint release kinds. No disjointness of physical boxes
is asserted before the existing slot deletion lemma is applied. -/
theorem comparison_union [DecidableEq A] (I : Input A) (hlabels : I.Distinct)
    (reserved : Finset A) (ls ss : Finset (Clock I × Clock I))
    (hls : NoReuse I ls) (hss : NoReuse I ss)
    (hL : ∀ b v, (b,v) ∈ ls → LargeRelease I b ∧ Eligible reserved true I v)
    (hS : ∀ b v, (b,v) ∈ ss → PairBirth I b ∧ Eligible reserved false I v) :
    (ls ∪ ss).card = ls.card+ss.card ∧ NoReuse I (ls ∪ ss) ∧
    (∀ b c u v a, (b,u) ∈ ls ∪ ss → (c,v) ∈ ls ∪ ss →
      SmallAt I u a → SmallAt I v a → b = c ∧ u = v) := by
  have hdis : Disjoint ls ss := by
    rw [Finset.disjoint_left]
    intro p hl hs
    exact release_pair_disjoint (hL p.1 p.2 hl).1 (hS p.1 p.2 hs).1
  have hm : NoReuse I (ls ∪ ss) := by
    constructor
    · intro b u v hu hv
      rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
      · exact hls.1 b u v hu hv
      · exact (release_pair_disjoint (hL b u hu).1 (hS b v hv).1).elim
      · exact (release_pair_disjoint (hL b v hv).1 (hS b u hu).1).elim
      · exact hss.1 b u v hu hv
    · intro b c v hb hc
      rcases Finset.mem_union.mp hb with hb | hb <;> rcases Finset.mem_union.mp hc with hc | hc
      · exact hls.2 b c v hb hc
      · exact (reserved_demand_disjoint reserved I v (hL b v hb).2 (hS c v hc).2).elim
      · exact (reserved_demand_disjoint reserved I v (hL c v hc).2 (hS b v hb).2).elim
      · exact hss.2 b c v hb hc
  refine ⟨Finset.card_union_of_disjoint hdis,hm,?_⟩
  intro b c u v a hu hv ha ha'
  have he := hlabels u v a ha.1 ha'.1
  subst v
  exact ⟨hm.2 b c u hu hv,rfl⟩

end BFAsymptotic.WarmClock
