import BFAbsolute.Head.DosaSgallNormalizeFirst
import BFAbsolute.Head.DosaSgallNormalizeLast
import BFAbsolute.Head.DosaSgallNormalizeMiddle

/-! The actual first two Appendix C coordinates give simultaneous (i), (ii),
and (v). The remaining coordinates can refine the same minimization. -/

namespace BFAbsolute.DosaSgall

open BFShared

/-- The frozen rational violating premise supplies a candidate with a chosen
optimal assignment. -/
theorem nonempty_normalizationCandidate
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) : Nonempty NormalizationCandidate := by
  obtain ⟨I, π, hr, hb⟩ := hex
  obtain ⟨p, hp⟩ := (opt_spec I).2.1
  exact ⟨⟨I, π, p, hp, hr, hb⟩⟩

/-- The two actual leading coordinates, independent of the eventual
pair/triple defect definitions. -/
noncomputable def normalizationPrefix (x : NormalizationCandidate) : ℕ × ℕ :=
  (x.I.n, singletonViolations x.I x.π)

/-- Minimality among all rational violations with a selected optimum, not
just among candidates that already satisfy any normalization condition. -/
def NormalizationPrefixMinimal (x : NormalizationCandidate) : Prop :=
  ∀ y : NormalizationCandidate,
    ¬ Prod.Lex (· < ·) (· < ·) (normalizationPrefix y) (normalizationPrefix x)

/-- The same rational candidate (and chosen optimal assignment) has all
three verified normalization conditions and globally minimal prefix. -/
structure NormalizationPrefixState (x : NormalizationCandidate) : Prop where
  minimal : NormalizationPrefixMinimal x
  singletonSuffix : SingletonSuffix x.I x.π
  refusedReceiptSingleton : RefusedReceiptSingleton x.I x.π
  laterRefusal : LaterRefusal x.I x.π

/-- The item-minimality signature consumed by the strict deletion/merging
lemmas, extracted from prefix minimality. -/
theorem NormalizationPrefixMinimal.items {x : NormalizationCandidate}
    (h : NormalizationPrefixMinimal x) (J : Instance) (σ : Order J)
    (hr : ∀ a, ∃ q : ℚ, J.size a = q) (hb : ¬ bins J σ ≤ (17 * opt J) / 10) :
    x.I.n ≤ J.n := by
  obtain ⟨p, hp⟩ := (opt_spec J).2.1
  let y : NormalizationCandidate := ⟨J, σ, p, hp, hr, hb⟩
  exact le_of_not_gt (fun hn => h y (Prod.Lex.left _ _ hn))

/-- A candidate minimal in the actual prefix satisfies (i), (ii), and (v)
simultaneously. The reorder in (i) keeps the selected assignment, while (ii)
and (v) contradict the first coordinate regardless of the new assignment. -/
theorem NormalizationPrefixMinimal.toState {x : NormalizationCandidate}
    (h : NormalizationPrefixMinimal x) : NormalizationPrefixState x := by
  refine ⟨h, ?_, ?_, ?_⟩
  · by_contra hn
    obtain ⟨σ, hr, _, hb, hdec⟩ :=
      normalize_singleton_suffix_violation x.I x.π x.rational x.violates hn
    let y : NormalizationCandidate := ⟨x.I, σ, x.assignment, x.feasible, hr, hb⟩
    exact h y hdec
  · exact minimal_violation_refused_receipt_singleton x.I x.π x.rational x.violates h.items
  · exact minimal_violation_later_refusal x.I x.π x.rational x.violates h.items

/-- Extend the actual prefix with any proposed pair and triple coordinates.
Their intended definitions are supplied by the remaining reductions. -/
noncomputable def normalizationMeasureWith
    (pairDefects tripleDefects : NormalizationCandidate → ℕ) (x : NormalizationCandidate) :
    NormalizationMeasure :=
  (x.I.n, singletonViolations x.I x.π, pairDefects x, tripleDefects x)

/-- A reduction plug-in must produce a genuine candidate decreasing the full
measure, rather than rely on equal load multisets to infer trace facts. -/
def NormalizationDownstep (pairDefects tripleDefects : NormalizationCandidate → ℕ)
    (x : NormalizationCandidate) : Prop :=
  ∃ y : NormalizationCandidate,
    NormalizationLess (normalizationMeasureWith pairDefects tripleDefects y)
      (normalizationMeasureWith pairDefects tripleDefects x)

/-- A decrease of the actual prefix persists under any trailing coordinates. -/
theorem normalizationLess_of_prefix {x y : NormalizationCandidate}
    (pairDefects tripleDefects : NormalizationCandidate → ℕ)
    (h : Prod.Lex (· < ·) (· < ·) (normalizationPrefix y) (normalizationPrefix x)) :
    NormalizationLess (normalizationMeasureWith pairDefects tripleDefects y)
      (normalizationMeasureWith pairDefects tripleDefects x) := by
  generalize hx : normalizationPrefix x = a at h
  generalize hy : normalizationPrefix y = b at h
  cases h with
  | left _ _ hlt =>
    apply normalizationLess_of_items
    exact (congrArg Prod.fst hy).trans_lt (hlt.trans_le (congrArg Prod.fst hx).symm.le)
  | right _ hlt =>
    have he : y.I.n = x.I.n := (congrArg Prod.fst hy).trans (congrArg Prod.fst hx).symm
    have hs : singletonViolations y.I y.π < singletonViolations x.I x.π :=
      (congrArg Prod.snd hy).trans_lt (hlt.trans_le (congrArg Prod.snd hx).symm.le)
    unfold normalizationMeasureWith NormalizationLess
    rw [he]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hs)

/-- Choosing a full lexicographic minimum with arbitrary trailing coordinates
still minimizes the actual first two coordinates and enforces (i), (ii), (v).
The minimum rules out any verified `NormalizationDownstep` at this candidate. -/
theorem exists_normalization_prefixState_lex_minimal (hex : Nonempty NormalizationCandidate)
    (pairDefects tripleDefects : NormalizationCandidate → ℕ) :
    ∃ x : NormalizationCandidate, NormalizationPrefixState x ∧
      ¬ NormalizationDownstep pairDefects tripleDefects x := by
  classical
  let measure := normalizationMeasureWith pairDefects tripleDefects
  have hw : WellFounded (fun y x => NormalizationLess (measure y) (measure x)) :=
    InvImage.wf measure
      ((Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf)
  obtain ⟨x, _, hmin⟩ := hw.has_min Set.univ ⟨Classical.choice hex, Set.mem_univ _⟩
  have hn : ¬ NormalizationDownstep pairDefects tripleDefects x := by
    rintro ⟨y, hy⟩
    exact hmin y (Set.mem_univ _) hy
  have hp : NormalizationPrefixMinimal x := fun y hy =>
    hn ⟨y, normalizationLess_of_prefix pairDefects tripleDefects hy⟩
  exact ⟨x, hp.toState, hn⟩

/-- The frozen premise yields a prefix-minimal candidate with its chosen
optimal assignment and all three actual conditions. -/
theorem exists_normalization_prefixState
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ x : NormalizationCandidate, NormalizationPrefixState x := by
  obtain ⟨x, hx, _⟩ := exists_normalization_prefixState_lex_minimal
    (nonempty_normalizationCandidate hex) (fun _ => 0) (fun _ => 0)
  exact ⟨x, hx⟩

/-- Actual simultaneous normalization of (i), (ii), and (v) on one violation.
No assumption about (iii), (iv), their coordinates, or distinct subset sums
is needed. -/
theorem exists_violation_normalized_i_ii_v
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      (¬ bins I π ≤ (17 * opt I) / 10) ∧ SingletonSuffix I π ∧
      RefusedReceiptSingleton I π ∧ LaterRefusal I π := by
  obtain ⟨x, hx⟩ := exists_normalization_prefixState hex
  exact ⟨x.I, x.π, x.rational, x.violates, hx.singletonSuffix, hx.refusedReceiptSingleton, hx.laterRefusal⟩

/-- Interface for the two remaining reductions. The (iii) step may use the
verified prefix state, and the (iv) step may additionally use (iii). Both
must strictly decrease the same full measure. -/
theorem normalize_prefixState_with_middle (hex : Nonempty NormalizationCandidate)
    (pairDefects tripleDefects : NormalizationCandidate → ℕ)
    (conditionIII conditionIV : NormalizationCandidate → Prop)
    (downIII : ∀ x, NormalizationPrefixState x → ¬ conditionIII x →
      NormalizationDownstep pairDefects tripleDefects x)
    (downIV : ∀ x, NormalizationPrefixState x → conditionIII x → ¬ conditionIV x →
      NormalizationDownstep pairDefects tripleDefects x) :
    ∃ x : NormalizationCandidate, NormalizationPrefixState x ∧ conditionIII x ∧ conditionIV x := by
  obtain ⟨x, hx, hmin⟩ := exists_normalization_prefixState_lex_minimal hex pairDefects tripleDefects
  have hIII : conditionIII x := by
    by_contra hn
    exact hmin (downIII x hx hn)
  have hIV : conditionIV x := by
    by_contra hn
    exact hmin (downIV x hx hIII hn)
  exact ⟨x, hx, hIII, hIV⟩

end BFAbsolute.DosaSgall
