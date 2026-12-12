import BFAbsolute.Head.DosaSgallNormalizeFirstJoint
import BFAbsolute.Head.DosaSgallPerturbGroups

/-! The actual first two Appendix C coordinates can be minimized among
rational violations with distinct subset sums. Deletions use the actual
surviving word and size restriction, not an arbitrary shorter witness. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- Restricting to a duplicate-free subword uses disjoint singleton blocks. -/
theorem distinctSubsetSums_subwordInstance (I : Instance) (w : List (Label I))
    (hw : 0 < w.length) (hnd : w.Nodup) (hg : DistinctSubsetSums I) :
    DistinctSubsetSums (subwordInstance I w hw) := by
  let block (j : Fin w.length) : Finset (Label I) := {w.get j}
  have hi := List.nodup_iff_injective_get.mp hnd
  have hh := subset_sums_injective_of_disjoint_blocks I.size block hg
    (fun j => Finset.singleton_nonempty _) (fun j k hjk => by
      simp only [block, Finset.disjoint_singleton]
      exact fun h => hjk (hi h))
  simpa [DistinctSubsetSums, block, subwordInstance] using hh

/-- A genuine merged-word size is a block sum: the representative's block
contains the two distinct original labels; every other block is a singleton.
`drop` must not survive as a second representative. -/
theorem distinctSubsetSums_mergedWordInstance (I : Instance) (w : List (Label I))
    (hw : 0 < w.length) (hnd : w.Nodup) (keep drop : Label I) (hne : keep ≠ drop)
    (hout : drop ∉ w) (hfit : I.size keep + I.size drop ≤ 1) (hg : DistinctSubsetSums I) :
    DistinctSubsetSums (mergedWordInstance I w hw keep drop hfit) := by
  classical
  let block (j : Fin w.length) : Finset (Label I) :=
    if w.get j = keep then {keep, drop} else {w.get j}
  have hn (j : Fin w.length) : (block j).Nonempty := by
    unfold block
    split <;> simp
  have hget (j : Fin w.length) : w.get j ≠ drop := fun h => hout (h ▸ List.get_mem w j)
  have hd (j k : Fin w.length) (hjk : j ≠ k) : Disjoint (block j) (block k) := by
    have hgk : w.get j ≠ w.get k := fun h => hjk ((List.nodup_iff_injective_get.mp hnd) h)
    by_cases hj : w.get j = keep <;> by_cases hk : w.get k = keep
    · exact (hgk (hj.trans hk.symm)).elim
    · simp only [block, if_pos hj, if_neg hk, Finset.disjoint_singleton_right,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hk, hget k⟩
    · simp only [block, if_neg hj, if_pos hk, Finset.disjoint_singleton_left,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hj, hget j⟩
    · simpa only [block, if_neg hj, if_neg hk, Finset.disjoint_singleton] using hgk
  have hsize (j : Fin w.length) : (∑ a ∈ block j, I.size a) =
      (mergedWordInstance I w hw keep drop hfit).size j := by
    change _ = mergedSize I keep drop (w.get j)
    by_cases h : w.get j = keep
    · simp only [block, mergedSize, if_pos h, Finset.sum_pair hne]
    · simp only [block, mergedSize, if_neg h, Finset.sum_singleton]
  have hh := subset_sums_injective_of_disjoint_blocks I.size block hg hn hd
  simpa only [DistinctSubsetSums, hsize] using hh

/-- The generic restriction of the frozen rational counterexample universe. -/
abbrev GenericNormalizationCandidate := {x : NormalizationCandidate // DistinctSubsetSums x.I}

/-- The checked perturbation is used once to populate the generic universe.
All normalization steps below stay in that universe by exact size identities. -/
theorem nonempty_genericNormalizationCandidate
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) : Nonempty GenericNormalizationCandidate := by
  obtain ⟨I, π, hr, hg, hb⟩ := exists_generic_rational_violation hex
  obtain ⟨p, hp⟩ := (opt_spec I).2.1
  exact ⟨⟨⟨I, π, p, hp, hr, hb⟩, hg⟩⟩

private theorem bins_subword_generic (I : Instance) (w : List (Label I)) (hw : 0 < w.length) :
    bins (subwordInstance I w hw) (Equiv.refl _) = (runFrom [] (w.map I.size)).length := by
  let u := List.ofFn (fun j : Fin w.length => j)
  have ht : u.take w.length = u := List.take_of_length_le (by simp [u])
  have hu : u.map w.get = w := by
    simpa only [u, List.map_ofFn, Function.comp_def] using List.ofFn_get w
  change (runFrom [] ((u.take w.length).map (fun j => I.size (w.get j)))).length = _
  rw [ht]
  calc
    _ = (runFrom [] ((u.map w.get).map I.size)).length := by
      simp only [List.map_map, Function.comp_def]
    _ = _ := by rw [hu]

/-- A nonempty duplicate-free replacement word of the same BF count gives a
new generic candidate. It uses only original labels and preserves feasibility
of the old rows via actual restriction, so the new optimum cannot increase. -/
theorem generic_candidate_of_subword (x : GenericNormalizationCandidate)
    (w : List (Label x.val.I)) (hw : 0 < w.length) (hnd : w.Nodup)
    (hb : (runFrom [] (w.map x.val.I.size)).length = bins x.val.I x.val.π) :
    ∃ y : GenericNormalizationCandidate, y.val.I = subwordInstance x.val.I w hw ∧
      y.val.I.n = w.length ∧ bins y.val.I y.val.π = bins x.val.I x.val.π ∧
      Feasible y.val.I (opt x.val.I) := by
  let J := subwordInstance x.val.I w hw
  let σ : Order J := Equiv.refl _
  have hc : bins J σ = bins x.val.I x.val.π := (bins_subword_generic x.val.I w hw).trans hb
  have hfeas : Feasible J (opt x.val.I) :=
    feasible_subwordInstance x.val.I w hw hnd x.val.assignment x.val.feasible
  have hopt : opt J ≤ opt x.val.I := (opt_spec J).2.2 _ hfeas
  have hbad : ¬ bins J σ ≤ (17 * opt J) / 10 := by
    intro h
    exact x.val.violates (hc ▸ h.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 hopt)))
  obtain ⟨p, hp⟩ := (opt_spec J).2.1
  let y : GenericNormalizationCandidate :=
    ⟨⟨J, σ, p, hp, fun a => x.val.rational (w.get a), hbad⟩,
      distinctSubsetSums_subwordInstance x.val.I w hw hnd x.property⟩
  exact ⟨y, rfl, rfl, hc, hfeas⟩

/-- Package a merged reduction as a generic candidate once the actual
replacement word's BF count is proved. The two old labels must belong to
the same selected optimal row, and the absorbed label must not survive. -/
theorem generic_candidate_of_mergedWord (x : GenericNormalizationCandidate)
    (w : List (Label x.val.I)) (hw : 0 < w.length) (hnd : w.Nodup) (keep drop : Label x.val.I)
    (hne : keep ≠ drop) (hout : drop ∉ w) (hfit : x.val.I.size keep + x.val.I.size drop ≤ 1)
    (he : x.val.assignment keep = x.val.assignment drop)
    (hb : (runFrom [] (w.map (mergedSize x.val.I keep drop))).length = bins x.val.I x.val.π) :
    ∃ y : GenericNormalizationCandidate, y.val.I = mergedWordInstance x.val.I w hw keep drop hfit ∧
      y.val.I.n = w.length ∧ bins y.val.I y.val.π = bins x.val.I x.val.π ∧
      Feasible y.val.I (opt x.val.I) := by
  let I := x.val.I
  let J := mergedWordInstance I w hw keep drop hfit
  let σ : Order J := Equiv.refl _
  have hword : (word J σ).map J.size = w.map (mergedSize I keep drop) := by
    change (List.ofFn (fun j : Fin w.length => j)).map
      (fun j => mergedSize I keep drop (w.get j)) = _
    simpa only [List.map_ofFn, Function.comp_def] using
      congrArg (List.map (mergedSize I keep drop)) (List.ofFn_get w)
  have hc : bins J σ = bins I x.val.π := by
    have ht : (word J σ).take J.n = word J σ := List.take_of_length_le (by simp [word])
    change (runFrom [] (((word J σ).take J.n).map J.size)).length = _
    rwa [ht, hword]
  have hfeas : Feasible J (opt I) :=
    feasible_mergedWordInstance I w hw hnd keep drop hout hfit x.val.assignment x.val.feasible he
  have hopt : opt J ≤ opt I := (opt_spec J).2.2 _ hfeas
  have hbad : ¬ bins J σ ≤ (17 * opt J) / 10 := by
    intro h
    exact x.val.violates (hc ▸ h.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 hopt)))
  have hrat (j : Label J) : ∃ q : ℚ, J.size j = q := by
    change ∃ q : ℚ, mergedSize I keep drop (w.get j) = q
    by_cases hj : w.get j = keep
    · obtain ⟨q, hq⟩ := x.val.rational keep
      obtain ⟨r, hr⟩ := x.val.rational drop
      exact ⟨q + r, by rw [mergedSize, if_pos hj, hq, hr, Rat.cast_add]⟩
    · rw [mergedSize, if_neg hj]
      exact x.val.rational (w.get j)
  obtain ⟨p, hp⟩ := (opt_spec J).2.1
  let y : GenericNormalizationCandidate := ⟨⟨J, σ, p, hp, hrat, hbad⟩,
    distinctSubsetSums_mergedWordInstance I w hw hnd keep drop hne hout hfit x.property⟩
  exact ⟨y, rfl, rfl, hc, hfeas⟩

/-- Appendix C (ii) strict reduction inside the generic universe. -/
theorem generic_normalize_refused_receipt (x : GenericNormalizationCandidate)
    (r : Fin (bins x.val.I x.val.π)) (j k : Fin x.val.I.n)
    (hj : destAt x.val.I x.val.π j = r.val) (hk : destAt x.val.I x.val.π k = r.val) (hjk : j ≠ k)
    (href : ∀ b : Fin (bins x.val.I x.val.π), b ≠ r →
      1 < bfLoad x.val.I x.val.π b + x.val.I.size (x.val.π j)) :
    ∃ y : GenericNormalizationCandidate, y.val.I.n < x.val.I.n := by
  let I := x.val.I
  let π := x.val.π
  let w := dropFiberKeepLast I π r j
  have hw : 0 < w.length := by simp [w, dropFiberKeepLast]
  obtain ⟨y, _, hn, _, _⟩ := generic_candidate_of_subword x w hw
    (dropFiberKeepLast_nodup I π r j hj) (dropFiberKeepLast_count I π r j href)
  exact ⟨y, hn.trans_lt (dropFiberKeepLast_shorter I π r j k hj hk hjk)⟩

/-- Appendix C (v) strict reduction inside the generic universe, via deletion
of the latest fitting receipt in the actual word. -/
theorem generic_normalize_later_fit (x : GenericNormalizationCandidate)
    (b : Fin (bins x.val.I x.val.π)) (j k₀ : Fin x.val.I.n) (hj : FinalReceipt x.val.I x.val.π b j)
    (hjk₀ : j < k₀) (hf₀ : bfLoad x.val.I x.val.π b + x.val.I.size (x.val.π k₀) ≤ 1) :
    ∃ y : GenericNormalizationCandidate, y.val.I.n + 1 = x.val.I.n := by
  classical
  let I := x.val.I
  let π := x.val.π
  let S := Finset.univ.filter (fun l : Fin I.n => j < l ∧ bfLoad I π b + I.size (π l) ≤ 1)
  have hS (l : Fin I.n) : l ∈ S ↔ j < l ∧ bfLoad I π b + I.size (π l) ≤ 1 := by simp [S]
  let hs : S.Nonempty := ⟨k₀, (hS k₀).mpr ⟨hjk₀, hf₀⟩⟩
  let k := S.max' hs
  obtain ⟨hjk, hf⟩ := (hS k).mp (Finset.max'_mem S hs)
  have hlast (l : Fin I.n) (hkl : k < l) : 1 < bfLoad I π b + I.size (π l) := by
    apply lt_of_not_ge
    intro hfl
    exact (not_le_of_gt hkl) (Finset.le_max' S l ((hS l).mpr ⟨hjk.trans hkl, hfl⟩))
  let w := (word I π).eraseIdx k.val
  have hwlen : w.length + 1 = I.n := by
    simp only [w, List.length_eraseIdx, word, List.length_ofFn, if_pos k.isLt]
    have := k.isLt
    omega
  have hw : 0 < w.length := by
    have ha : j.val < k.val := hjk
    have hb := k.isLt
    omega
  have hnd : w.Nodup := (List.nodup_ofFn_ofInjective π.injective).sublist (List.eraseIdx_sublist _ _)
  have hb : (runFrom [] (w.map I.size)).length = bins I π := by
    have ht : (word I π).take I.n = word I π := List.take_of_length_le (by simp [word])
    simpa only [skipReceiptState, ht, w] using (skip_latest_fit_trace I π b j k hj hjk hf hlast).1
  obtain ⟨y, _, hn, _, _⟩ := generic_candidate_of_subword x w hw hnd hb
  exact ⟨y, (congrArg (· + 1) hn).trans hwlen⟩

/-- Minimality of the actual first two coordinates within the distinct-subset-
sum universe. This does not assert minimality over arbitrary rational sizes. -/
def GenericNormalizationPrefixMinimal (x : GenericNormalizationCandidate) : Prop :=
  ∀ y : GenericNormalizationCandidate,
    ¬ Prod.Lex (· < ·) (· < ·) (normalizationPrefix y.val) (normalizationPrefix x.val)

structure GenericNormalizationPrefixState (x : GenericNormalizationCandidate) : Prop where
  minimal : GenericNormalizationPrefixMinimal x
  singletonSuffix : SingletonSuffix x.val.I x.val.π
  refusedReceiptSingleton : RefusedReceiptSingleton x.val.I x.val.π
  laterRefusal : LaterRefusal x.val.I x.val.π

/-- Strict-deletion and merge reductions can test only the item coordinate,
provided they have established genericity of the new candidate. -/
theorem GenericNormalizationPrefixMinimal.items {x : GenericNormalizationCandidate}
    (h : GenericNormalizationPrefixMinimal x) (y : GenericNormalizationCandidate) :
    x.val.I.n ≤ y.val.I.n :=
  le_of_not_gt (fun hn => h y (Prod.Lex.left _ _ hn))

/-- All three verified conditions on one generic prefix-minimal candidate. -/
theorem GenericNormalizationPrefixMinimal.toState {x : GenericNormalizationCandidate}
    (h : GenericNormalizationPrefixMinimal x) : GenericNormalizationPrefixState x := by
  let I := x.val.I
  let π := x.val.π
  refine ⟨h, ?_, ?_, ?_⟩
  · by_contra hn
    obtain ⟨σ, hr, _, hb, hdec⟩ := normalize_singleton_suffix_violation I π x.val.rational x.val.violates hn
    let y : GenericNormalizationCandidate :=
      ⟨⟨I, σ, x.val.assignment, x.val.feasible, hr, hb⟩, x.property⟩
    exact h y hdec
  · intro r j hj href
    ext k
    simp only [mem_receipts, k.isLt, true_and, Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hne
      obtain ⟨y, hy⟩ := generic_normalize_refused_receipt x r j k hj hk.symm (Ne.symm hne) href
      exact (not_lt_of_ge (h.items y)) hy
    · rintro rfl
      exact hj.symm
  · intro b j hj k hjk
    apply lt_of_not_ge
    intro hf
    obtain ⟨y, hy⟩ := generic_normalize_later_fit x b j k hj hjk hf
    have hm := h.items y
    omega

/-- A full reduction in the generic universe must return another certified
generic candidate; its pair/triple counts can be defined on the ordinary
candidate because they are computed from its actual trace and assignment. -/
def GenericNormalizationDownstep (pairDefects tripleDefects : NormalizationCandidate → ℕ)
    (x : GenericNormalizationCandidate) : Prop :=
  ∃ y : GenericNormalizationCandidate,
    NormalizationLess (normalizationMeasureWith pairDefects tripleDefects y.val)
      (normalizationMeasureWith pairDefects tripleDefects x.val)

/-- Choose a lexicographic minimum of the genuine two-coordinate prefix
refined by arbitrary trailing coordinates, among generic candidates only. -/
theorem exists_generic_normalization_prefixState_lex_minimal (hex : Nonempty GenericNormalizationCandidate)
    (pairDefects tripleDefects : NormalizationCandidate → ℕ) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x ∧
      ¬ GenericNormalizationDownstep pairDefects tripleDefects x := by
  classical
  let measure (x : GenericNormalizationCandidate) := normalizationMeasureWith pairDefects tripleDefects x.val
  have hw : WellFounded (fun y x => NormalizationLess (measure y) (measure x)) :=
    InvImage.wf measure
      ((Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf)
  obtain ⟨x, _, hmin⟩ := hw.has_min Set.univ ⟨Classical.choice hex, Set.mem_univ _⟩
  have hn : ¬ GenericNormalizationDownstep pairDefects tripleDefects x := by
    rintro ⟨y, hy⟩
    exact hmin y (Set.mem_univ _) hy
  have hp : GenericNormalizationPrefixMinimal x := fun y hy =>
    hn ⟨y, normalizationLess_of_prefix pairDefects tripleDefects hy⟩
  exact ⟨x, hp.toState, hn⟩

/-- The frozen rational violating premise yields a generic candidate with the
chosen optimum and simultaneous (i), (ii), (v), including prefix minimality. -/
theorem exists_generic_normalization_prefixState
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x := by
  obtain ⟨x, hx, _⟩ := exists_generic_normalization_prefixState_lex_minimal
    (nonempty_genericNormalizationCandidate hex) (fun _ => 0) (fun _ => 0)
  exact ⟨x, hx⟩

/-- Actual simultaneous (i), (ii), (v), with distinct subset sums on the same
rational violation of the original frozen inequality. -/
theorem exists_generic_violation_normalized_i_ii_v
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧ DistinctSubsetSums I ∧
      (¬ bins I π ≤ (17 * opt I) / 10) ∧ SingletonSuffix I π ∧
      RefusedReceiptSingleton I π ∧ LaterRefusal I π := by
  obtain ⟨x, hx⟩ := exists_generic_normalization_prefixState hex
  exact ⟨x.val.I, x.val.π, x.val.rational, x.property, x.val.violates, hx.singletonSuffix,
    hx.refusedReceiptSingleton, hx.laterRefusal⟩

/-- Generic interface for (iii)/(iv), without imposing any tie semantics
beyond those of the actual trace. The (iv) reduction can use (iii). -/
theorem normalize_generic_prefixState_with_middle (hex : Nonempty GenericNormalizationCandidate)
    (pairDefects tripleDefects : NormalizationCandidate → ℕ)
    (conditionIII conditionIV : GenericNormalizationCandidate → Prop)
    (downIII : ∀ x, GenericNormalizationPrefixState x → ¬ conditionIII x →
      GenericNormalizationDownstep pairDefects tripleDefects x)
    (downIV : ∀ x, GenericNormalizationPrefixState x → conditionIII x → ¬ conditionIV x →
      GenericNormalizationDownstep pairDefects tripleDefects x) :
    ∃ x : GenericNormalizationCandidate, GenericNormalizationPrefixState x ∧ conditionIII x ∧ conditionIV x := by
  obtain ⟨x, hx, hmin⟩ := exists_generic_normalization_prefixState_lex_minimal hex pairDefects tripleDefects
  have hIII : conditionIII x := by
    by_contra hn
    exact hmin (downIII x hx hn)
  have hIV : conditionIV x := by
    by_contra hn
    exact hmin (downIV x hx hIII hn)
  exact ⟨x, hx, hIII, hIV⟩

end BFAbsolute.DosaSgall
