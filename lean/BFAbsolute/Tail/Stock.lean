import BFAbsolute.Tail.StockChoices

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut BFAbsolute.Prefix

noncomputable section

/-- Physical inventory fixed before any order is observed. The tail policy uses
only its two size thresholds and these labelled sets, never the realized guard. -/
structure Stock (I : Instance) (f : Assignment I) where
  pairs : PairInventory I f
  triples : TripleInventory I f

def fixed_stocks (I : Instance) (f : Assignment I) (hf : ∀ j, rowLoad I f j ≤ 1) : Stock I f :=
  ⟨pairInventory I f hf, tripleInventory I f hf⟩

namespace Stock

variable {I : Instance} {f : Assignment I} (s : Stock I f)

abbrev m : ℝ := s.triples.m
abbrev u : ℝ := s.pairs.u
private abbrev lo (j : ↥(tttRows f)) : Label I := (s.triples.labels j).lo
private abbrev mid (j : ↥(tttRows f)) : Label I := (s.triples.labels j).mid
private abbrev hi (j : ↥(tttRows f)) : Label I := (s.triples.labels j).hi
private abbrev big (j : ↥(ltRows f)) : Label I := (s.pairs.labels j).big
private abbrev mate (j : ↥(ltRows f)) : Label I := (s.pairs.labels j).mate

/-- For `neutral`, this is the empty reserved set. The actual neutral class is
assigned by `roleOf` to all otherwise unmarked labels. -/
def reserved : Role → Finset (Label I)
  | .narrowMin => s.triples.narrow.image s.lo
  | .otherMin => (Finset.univ \ s.triples.narrow).image s.lo
  | .broadMiddle => s.triples.cut.low.image s.mid
  | .starter => s.pairs.cut.low.image s.big
  | .mate => s.pairs.cut.high.image s.mate
  | .neutral => ∅

private theorem triple_pair_disjoint (U : Finset ↥(tttRows f)) (V : Finset ↥(ltRows f))
    (p : ↥(tttRows f) → Label I) (q : ↥(ltRows f) → Label I)
    (hp : ∀ j, f (p j) = j.val) (hq : ∀ j, f (q j) = j.val) : Disjoint (U.image p) (V.image q) := by
  apply assigned_images_disjoint U V p q hp hq
  intro a _ b _ he
  have hg := (Finset.disjoint_left.mp (full_rows_partition f).1 b.property)
  exact (hg (he ▸ a.property)).elim

private theorem lo_mid_disjoint (U V : Finset ↥(tttRows f)) : Disjoint (U.image s.lo) (V.image s.mid) := by
  apply assigned_images_disjoint U V s.lo s.mid (fun j => (s.triples.labels j).lo_row) (fun j => (s.triples.labels j).mid_row)
  intro a _ b _ he
  have h : a = b := Subtype.ext he
  subst b
  exact (s.triples.labels a).lo_mid

private theorem big_mate_disjoint (U V : Finset ↥(ltRows f)) : Disjoint (U.image s.big) (V.image s.mate) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k, _, he⟩ := Finset.mem_image.mp hb
  have hh : I.size (s.mate k) ≤ 1 / 2 := (s.pairs.labels k).mate_size.2
  rw [he] at hh
  exact (not_lt_of_ge hh) (s.pairs.labels j).big_size

set_option maxHeartbeats 800000 in
theorem reserved_disjoint {r q : Role} (hne : r ≠ q) : Disjoint (s.reserved r) (s.reserved q) := by
  have hlo : Disjoint (s.triples.narrow.image s.lo) ((Finset.univ \ s.triples.narrow).image s.lo) := by
    apply assigned_images_disjoint _ _ _ _ (fun j => (s.triples.labels j).lo_row) (fun j => (s.triples.labels j).lo_row)
    intro a ha b hb he
    have h : a = b := Subtype.ext he
    exact ((Finset.mem_sdiff.mp hb).2 (h ▸ ha)).elim
  have hLoBig (U : Finset ↥(tttRows f)) := triple_pair_disjoint U s.pairs.cut.low s.lo s.big
    (fun j => (s.triples.labels j).lo_row) (fun j => (s.pairs.labels j).big_row)
  have hLoMate (U : Finset ↥(tttRows f)) := triple_pair_disjoint U s.pairs.cut.high s.lo s.mate
    (fun j => (s.triples.labels j).lo_row) (fun j => (s.pairs.labels j).mate_row)
  have hMidBig := triple_pair_disjoint s.triples.cut.low s.pairs.cut.low s.mid s.big
    (fun j => (s.triples.labels j).mid_row) (fun j => (s.pairs.labels j).big_row)
  have hMidMate := triple_pair_disjoint s.triples.cut.low s.pairs.cut.high s.mid s.mate
    (fun j => (s.triples.labels j).mid_row) (fun j => (s.pairs.labels j).mate_row)
  cases r <;> cases q <;> simp only [reserved] <;> first
    | exact (hne rfl).elim
    | exact Finset.disjoint_empty_left _
    | exact Finset.disjoint_empty_right _
    | exact hlo
    | exact hlo.symm
    | exact s.lo_mid_disjoint _ _
    | exact (s.lo_mid_disjoint _ _).symm
    | exact s.big_mate_disjoint _ _
    | exact (s.big_mate_disjoint _ _).symm
    | exact hLoBig _
    | exact (hLoBig _).symm
    | exact hLoMate _
    | exact (hLoMate _).symm
    | exact hMidBig
    | exact hMidBig.symm
    | exact hMidMate
    | exact hMidMate.symm

theorem reserved_cap {a : Label I} {r : Role} (h : a ∈ s.reserved r) : roleCap s.m s.u (I.size a) r := by
  cases r <;> simp only [reserved, Finset.mem_image] at h
  · obtain ⟨j, hj, rfl⟩ := h
    exact ⟨(s.triples.labels j).lo_size, s.triples.narrow_size hj⟩
  · obtain ⟨j, _, rfl⟩ := h
    exact ⟨(s.triples.labels j).lo_size, triple_min_le_third (s.triples.labels j)⟩
  · obtain ⟨j, hj, rfl⟩ := h
    exact ⟨(s.triples.labels j).mid_size, s.triples.mid_le_m hj⟩
  · obtain ⟨j, hj, rfl⟩ := h
    exact ⟨(s.pairs.labels j).big_size, s.pairs.cut.low_bound j hj⟩
  · obtain ⟨j, hj, rfl⟩ := h
    refine ⟨(s.pairs.labels j).mate_size, ?_⟩
    linarith only [(s.pairs.labels j).total_le, s.pairs.cut.high_bound j hj]
  · exact trivial

theorem reserved_core {a : Label I} {r : Role} (h : a ∈ s.reserved r) : a ∈ coreLabels I := by
  have hc := s.reserved_cap h
  have hsize : (1 / 4 : ℝ) < I.size a := by
    cases r
    · exact hc.1.1
    · exact hc.1.1
    · exact hc.1.1
    · linarith only [hc.1]
    · exact hc.1.1
    · exact (Finset.notMem_empty _ h).elim
  exact mem_rowCore.mpr ⟨Finset.mem_univ _, hsize⟩

/-- Every label has just one of the six role flags, including neutral. -/
def roleOf (a : Label I) : Role := by
  classical
  exact if h : ∃ r, a ∈ s.reserved r then Classical.choose h else .neutral

theorem roleOf_eq_iff {a : Label I} {r : Role} (hr : r ≠ .neutral) : s.roleOf a = r ↔ a ∈ s.reserved r := by
  classical
  unfold roleOf
  split_ifs with h
  · constructor
    · intro he
      simpa only [he] using Classical.choose_spec h
    · intro ha
      by_contra hne
      exact (Finset.disjoint_left.mp (s.reserved_disjoint hne) (Classical.choose_spec h)) ha
  · exact ⟨fun he => (hr he.symm).elim, fun ha => (h ⟨r, ha⟩).elim⟩

theorem roleOf_cap (a : Label I) : roleCap s.m s.u (I.size a) (s.roleOf a) := by
  by_cases h : s.roleOf a = .neutral
  · rw [h]; exact trivial
  · exact s.reserved_cap ((s.roleOf_eq_iff h).mp rfl)

theorem reserved_count_narrow : (s.reserved .narrowMin).card = halfUp (tttRows f).card := by
  rw [reserved, stock_image_card _ _ (assigned_injective s.lo (fun j => (s.triples.labels j).lo_row)), s.triples.narrow_count]

theorem reserved_count_other : (s.reserved .otherMin).card = (tttRows f).card / 2 := by
  rw [reserved, stock_image_card _ _ (assigned_injective s.lo (fun j => (s.triples.labels j).lo_row)),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe, s.triples.narrow_count]
  unfold halfUp
  omega

theorem reserved_count_middle : (s.reserved .broadMiddle).card = halfUp (tttRows f).card := by
  rw [reserved, stock_image_card _ _ (assigned_injective s.mid (fun j => (s.triples.labels j).mid_row)), s.triples.cut.low_count]

theorem reserved_count_starter : (s.reserved .starter).card = ltRank (ltRows f).card := by
  rw [reserved, stock_image_card _ _ (assigned_injective s.big (fun j => (s.pairs.labels j).big_row)), s.pairs.cut.low_count]

theorem reserved_count_mate : (3 / 5 : ℝ) * (ltRows f).card ≤ ((s.reserved .mate).card : ℝ) := by
  by_cases h : 0 < (ltRows f).card
  · rw [reserved, stock_image_card _ _ (assigned_injective s.mate (fun j => (s.pairs.labels j).mate_row)),
      s.pairs.cut.high_count (by rwa [Fintype.card_coe]), Fintype.card_coe]
    exact (ltRank_bounds _).2.2
  · have he : (ltRows f).card = 0 := by omega
    rw [he, Nat.cast_zero, mul_zero]
    positivity

/-- Independent volume mark: the high side of LT large labels. -/
def highLarge : Finset (Label I) := s.pairs.cut.high.image s.big

theorem highLarge_size {a : Label I} (ha : a ∈ s.highLarge) : 1 / 2 < I.size a ∧ s.u ≤ I.size a := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨(s.pairs.labels j).big_size, s.pairs.cut.high_bound j hj⟩

theorem highLarge_count : (3 / 5 : ℝ) * (ltRows f).card ≤ (s.highLarge.card : ℝ) := by
  have h : s.highLarge.card = (s.reserved .mate).card := by
    rw [highLarge, reserved, stock_image_card _ _ (assigned_injective s.big (fun j => (s.pairs.labels j).big_row)),
      stock_image_card _ _ (assigned_injective s.mate (fun j => (s.pairs.labels j).mate_row))]
  rw [h]
  exact s.reserved_count_mate

/-- In the unclamped case take the chosen upper-half triple rows. -/
def highTripleRows : Finset (Rows I) :=
  if 1 / 3 < s.m then s.triples.narrow.image Subtype.val else ∅

theorem highTripleRows_sub : s.highTripleRows ⊆ tttRows f := by
  unfold highTripleRows
  split_ifs
  · intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    exact j.property
  · exact Finset.empty_subset _

theorem highTripleRows_count (hm : 1 / 3 < s.m) : (tttRows f).card ≤ 2 * s.highTripleRows.card := by
  rw [highTripleRows, if_pos hm, stock_image_card _ _ Subtype.val_injective, s.triples.narrow_count]
  exact (halfUp_bounds _).2.1

theorem highTripleRows_two_high {j : Rows I} (hj : j ∈ s.highTripleRows) :
    2 ≤ ∑ i ∈ optRow f j, highUnit (I.size i) := by
  unfold highTripleRows at hj
  split_ifs at hj with hm
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    have hmi := s.triples.mid_high (s.triples.narrow_hi hr) hm
    have hhi := hmi.trans_le (s.triples.labels r).le_last
    have hsub : ({s.mid r, s.hi r} : Finset (Label I)) ⊆ optRow f r.val := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_optRow, mem_optRow]
      exact ⟨(s.triples.labels r).mid_row, (s.triples.labels r).hi_row⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => highUnit (I.size i)) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by simpa using (s.triples.labels r).mid_hi), Finset.sum_singleton] at hh
    simp only [highUnit, if_pos hmi.le, if_pos hhi.le] at hh
    exact hh
  · exact (Finset.notMem_empty _ hj).elim

/-- Mark exactly one label per triple count, from the pool of two high labels
per upper-median row. The selected labels need not come from distinct rows. -/
theorem highMedium_exists (hm : 1 / 3 < s.m) : ∃ H : Finset (Label I), H.card = (tttRows f).card ∧
    ∀ a ∈ H, Medium (I.size a) ∧ 1 / 3 < I.size a := by
  let M := s.triples.narrow.image s.mid
  let H := s.triples.narrow.image s.hi
  have hd : Disjoint M H := by
    apply assigned_images_disjoint _ _ _ _ (fun j => (s.triples.labels j).mid_row) (fun j => (s.triples.labels j).hi_row)
    intro a _ b _ he
    have he' : a = b := Subtype.ext he
    subst b
    exact (s.triples.labels a).mid_hi
  have hc : (tttRows f).card ≤ (M ∪ H).card := by
    rw [Finset.card_union_of_disjoint hd]
    dsimp only [M, H]
    rw [stock_image_card _ _ (assigned_injective s.mid (fun j => (s.triples.labels j).mid_row)),
      stock_image_card _ _ (assigned_injective s.hi (fun j => (s.triples.labels j).hi_row)), s.triples.narrow_count]
    have := (halfUp_bounds (tttRows f).card).2.1
    omega
  obtain ⟨U, hU, hcard⟩ := Finset.le_card_iff_exists_subset_card.mp hc
  refine ⟨U, hcard, fun a ha => ?_⟩
  rcases Finset.mem_union.mp (hU ha) with h | h
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(s.triples.labels r).mid_size, s.triples.mid_high (s.triples.narrow_hi hr) hm⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(s.triples.labels r).hi_size, (s.triples.mid_high (s.triples.narrow_hi hr) hm).trans_le (s.triples.labels r).le_last⟩

theorem empty_pair_stocks (h : (ltRows f).card = 0) : s.u = 2 / 3 ∧
    (s.reserved .starter).card = 0 ∧ (s.reserved .mate).card = 0 ∧ s.highLarge.card = 0 := by
  have hc : Fintype.card ↥(ltRows f) = 0 := (Fintype.card_coe _).trans h
  have hhigh := Finset.card_le_univ s.pairs.cut.high
  rw [hc] at hhigh
  have he : s.pairs.cut.high.card = 0 := Nat.eq_zero_of_le_zero hhigh
  refine ⟨s.pairs.cut.empty_threshold hc, by rw [s.reserved_count_starter, h]; rfl, ?_, ?_⟩
  · rw [reserved, stock_image_card _ _ (assigned_injective s.mate (fun j => (s.pairs.labels j).mate_row)), he]
  · rw [highLarge, stock_image_card _ _ (assigned_injective s.big (fun j => (s.pairs.labels j).big_row)), he]

theorem empty_triple_stocks (h : (tttRows f).card = 0) : s.m = 1 / 3 ∧
    (s.reserved .narrowMin).card = 0 ∧ (s.reserved .otherMin).card = 0 ∧
    (s.reserved .broadMiddle).card = 0 ∧ s.highTripleRows.card = 0 := by
  have hc : Fintype.card ↥(tttRows f) = 0 := (Fintype.card_coe _).trans h
  have hm : s.m = 1 / 3 := by
    change max (1 / 3) s.triples.cut.threshold = _
    rw [s.triples.cut.empty_threshold hc, max_self]
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · rw [s.reserved_count_narrow, h]; rfl
  · rw [s.reserved_count_other, h]
  · rw [s.reserved_count_middle, h]; rfl
  · simp [highTripleRows, hm]

end Stock

end

end BFAbsolute.Tail
