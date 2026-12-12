import BFAbsolute.Head.DosaSgallNormalizeMiddleFourthJoint
import BFAbsolute.Head.DosaSgallClassesNormalize
import BFAbsolute.Head.DosaSgallRational

/-! Connect the all-five rational normalization to the actual class selection.
In particular the class condition on the third receipt is the same statement
on the original clock, with the originally chosen optimal assignment. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

private theorem adjacent_positions {α : Type*} {a b : α} {w : List α} (h : Adjacent a b w) :
    ∃ i j : Fin w.length, i.val + 1 = j.val ∧ w.get i = a ∧ w.get j = b := by
  induction h with
  | here l => exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, rfl, rfl, rfl⟩
  | there x _ ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := ih
    exact ⟨i.succ, j.succ, congrArg Nat.succ hij, hi, hj⟩

private theorem adjacent_clock (I : Instance) (π : Order I) {c d : Fin I.n}
    (h : Adjacent (π c) (π d) (word I π)) : c.val + 1 = d.val := by
  obtain ⟨i, j, hij, hi, hj⟩ := adjacent_positions h
  let u : Fin I.n := ⟨i.val, by simpa [word] using i.isLt⟩
  let v : Fin I.n := ⟨j.val, by simpa [word] using j.isLt⟩
  have hu : π u = π c := by simpa [word, u, List.get_eq_getElem] using hi
  have hv : π v = π d := by simpa [word, v, List.get_eq_getElem] using hj
  have he : u.val + 1 = v.val := hij
  rwa [π.injective hu, π.injective hv] at he

/-- An actual third-receipt certificate identifies the three leading labels
of the same fibre of the full tagged tape. -/
theorem openingTripleAt_eq_clock_third (I : Instance) (π : Order I)
    (b : Fin (bins I π)) (h : (receipts I π b.val I.n).card ≠ 1) (j : Fin I.n)
    (hj : ClassSelection.IsThirdReceipt b h j) : openingTripleAt b.val (taggedRun I.size [] (word I π)) =
      some (π (binOpener I π b), π (binSecond I π b h), π j) := by
  let p (j : Fin I.n) : Bool := decide (destAt I π j = b.val)
  let L := (List.finRange I.n).filter p
  let c := binOpener I π b
  let d := binSecond I π b h
  have hmem (i) : i ∈ L ↔ i ∈ receipts I π b.val I.n := by simp [L, p, i.isLt, eq_comm]
  have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_finRange I.n).filter _
  have hc : c ∈ L := (hmem c).mpr (binOpener_mem I π b)
  have hd' := Finset.mem_erase.mp (binSecond_mem_erase I π b h)
  have hd : d ∈ L := (hmem d).mpr hd'.2
  have hjL : j ∈ L := (hmem j).mpr (mem_receipts.mpr ⟨j.isLt, (congrArg Fin.val hj.1).symm⟩)
  have hcj : c < j := (mem_receipts.mp (by rw [hj.2]; simp [c])).1
  have hdj : d < j := (mem_receipts.mp (by rw [hj.2]; simp [d])).1
  have hfilter : rankFiber b.val (taggedRun I.size [] (word I π)) = L.map π := by
    have htags : taggedRun I.size [] (word I π) =
        (List.finRange I.n).map (fun i => (π i, destAt I π i)) := by
      rw [taggedRun_word]
      simp [List.finRange, List.map_ofFn, Function.comp_def]
    rw [htags, rankFiber, List.filterMap_map]
    unfold L
    rw [← List.filterMap_eq_filter, List.map_filterMap]
    congr 1
    funext i
    by_cases hi : destAt I π i = b.val <;> simp [p, Option.guard, hi]
  unfold openingTripleAt
  rw [hfilter]
  cases hL : L with
  | nil => simp [hL] at hc
  | cons u t =>
    rw [hL, List.pairwise_cons] at hsorted
    have hu : u = c := by
      apply le_antisymm
      · rcases List.mem_cons.mp (hL ▸ hc) with he | hm
        · exact he.ge
        · exact (hsorted.1 c hm).le
      · exact binOpener_le I π b ((hmem u).mp (hL.symm ▸ List.mem_cons_self))
    have hdmem : d ∈ t := (List.mem_cons.mp (hL ▸ hd)).resolve_left (fun he => hd'.1 (he.trans hu))
    have hjmem : j ∈ t := (List.mem_cons.mp (hL ▸ hjL)).resolve_left (fun he => hcj.ne (he.trans hu).symm)
    cases ht : t with
    | nil => simp [ht] at hdmem
    | cons v r =>
      rw [ht, List.pairwise_cons] at hsorted
      have hvc : v ≠ c := fun he => (hsorted.1 v (by simp)).ne (hu.trans he.symm)
      have hv : v = d := by
        apply le_antisymm
        · rcases List.mem_cons.mp (ht ▸ hdmem) with he | hm
          · exact he.ge
          · exact (hsorted.2.1 d hm).le
        · have he : v ∈ (receipts I π b.val I.n).erase c :=
            Finset.mem_erase.mpr ⟨hvc, (hmem v).mp (by rw [hL, ht]; simp)⟩
          exact Finset.min'_le _ _ he
      have hjr : j ∈ r := (List.mem_cons.mp (ht ▸ hjmem)).resolve_left (fun he => hdj.ne (he.trans hv).symm)
      cases hr : r with
      | nil => simp [hr] at hjr
      | cons k w =>
        rw [hr, List.pairwise_cons] at hsorted
        have hkL : k ∈ L := by rw [hL, ht, hr]; simp
        have hk : k = j := by
          apply le_antisymm
          · rcases List.mem_cons.mp (hr ▸ hjr) with he | hm
            · exact he.ge
            · exact (hsorted.2.2.1 j hm).le
          · by_contra! hlt
            have hkm : k ∈ receipts I π b.val j.val :=
              mem_receipts.mpr ⟨hlt, (mem_receipts.mp ((hmem k).mp hkL)).2⟩
            rw [hj.2, Finset.mem_insert, Finset.mem_singleton] at hkm
            rcases hkm with he | he
            · exact (hsorted.1 k (by simp)).ne (hu.trans he.symm)
            · exact (hsorted.2.1 k (by simp)).ne (hv.trans he.symm)
        simp only [List.map_cons, hu, hv, hk]
        rfl

private theorem adjacent_second_third {α : Type*} (l r : List α) (a b c : α) :
    Adjacent b c (l ++ [a, b, c] ++ r) := by
  induction l with
  | nil => exact .there a (.here r)
  | cons x l ih => exact .there x ih

/-- Transfer (iv) from the normalized tape to the original arrival clock
and to the exact optimum supplied to class selection. -/
theorem classOpeningTriples_of_normalized (x : NormalizationCandidate) (hiv : AdjacentOpeningTriples x) :
    (selectClasses x.I x.π x.assignment x.feasible).ClassOpeningTriples := by
  intro b hb j hj hsize hcount
  let c := binOpener x.I x.π b
  let d := binSecond x.I x.π b hb
  obtain ⟨⟨l, r, hw⟩, hcd, hcj, hdj⟩ := hiv b.val (x.π c) (x.π d) (x.π j) j
    (openingTripleAt_eq_clock_third x.I x.π b hb j hj) hsize rfl hcount
  have hadj : Adjacent (x.π d) (x.π j) (word x.I x.π) :=
    hw.symm ▸ adjacent_second_third l r (x.π c) (x.π d) (x.π j)
  exact ⟨adjacent_clock x.I x.π hadj, hcd, hcj, hdj⟩

/-- The selected classes use the exact assignment of the all-five
lexicographic minimum; there is no new offline choice at this bridge. -/
theorem normalizedClassSelection_of_all_five (x : GenericNormalizationCandidate)
    (hx : GenericNormalizationPrefixState x) (hiii : AdjacentOpeningPairs x.val)
    (hiv : AdjacentOpeningTriples x.val) :
    (selectClasses x.val.I x.val.π x.val.assignment x.val.feasible).NormalizedClassTrace := by
  let s := selectClasses x.val.I x.val.π x.val.assignment x.val.feasible
  exact s.normalizedClassTrace_of_tape hx.singletonSuffix hx.refusedReceiptSingleton hiii
    (classOpeningTriples_of_normalized x.val hiv) hx.laterRefusal

/-- A violation of the frozen rational cap yields one fully actual
normalized class trace. Its labels, selected optimum, and optional
special labels are those of a single generic rational violation. -/
theorem exists_normalized_class_violation
    (hex : ∃ (I : Instance) (π : Order I), (∀ a, ∃ q : ℚ, I.size a = q) ∧
      ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (I : Instance) (π : Order I) (s : ClassSelection I π),
      (∀ a, ∃ q : ℚ, I.size a = q) ∧ DistinctSubsetSums I ∧
      (¬ bins I π ≤ (17 * opt I) / 10) ∧ s.NormalizedClassTrace := by
  obtain ⟨x, hx, hiii, hiv⟩ := normalize_rational_violation_all_five hex
  exact ⟨x.val.I, x.val.π, selectClasses x.val.I x.val.π x.val.assignment x.val.feasible,
    x.val.rational, x.property, x.val.violates, normalizedClassSelection_of_all_five x hx hiii hiv⟩

/-- Any real pointwise violation gives a rational generic normalized-class
violation of the same frozen inequality. Neither normalization nor the
class selection adds any assumption to the source real violation. -/
theorem exists_normalized_class_violation_of_real (I : Instance) (π : Order I)
    (hbad : ¬ bins I π ≤ (17 * opt I) / 10) :
    ∃ (J : Instance) (σ : Order J) (s : ClassSelection J σ),
      (∀ a, ∃ q : ℚ, J.size a = q) ∧ DistinctSubsetSums J ∧
      (¬ bins J σ ≤ (17 * opt J) / 10) ∧ s.NormalizedClassTrace := by
  obtain ⟨f, hp, hc, hrat, _, hb, ho⟩ := rational_trace_transfer I π
  apply exists_normalized_class_violation
  refine ⟨mapSizes I f hp hc, π, hrat, ?_⟩
  intro hcap
  exact hbad (hb ▸ hcap.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 17 ho)))

end BFAbsolute.DosaSgall
