import BFAbsolute.Head.DosaSgallClassesFreaky
import BFAbsolute.Head.DosaSgallNormalizeMiddleTie

/-! The opening-pair normalization on labelled tapes is the same condition
as the one on the actual receipt minima used by the bin classes. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

private theorem adjacent_positions {α : Type*} {a b : α} {w : List α} (h : Adjacent a b w) :
    ∃ i j : Fin w.length, i.val + 1 = j.val ∧ w.get i = a ∧ w.get j = b := by
  induction h with
  | here l => exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩, rfl, rfl, rfl⟩
  | there x _ ih =>
    obtain ⟨i, j, hij, hi, hj⟩ := ih
    exact ⟨i.succ, j.succ, congrArg Nat.succ hij, hi, hj⟩

private theorem adjacent_word_clock (I : Instance) (π : Order I) {c d : Fin I.n}
    (h : Adjacent (π c) (π d) (word I π)) : c.val + 1 = d.val := by
  obtain ⟨i, j, hij, hi, hj⟩ := adjacent_positions h
  let u : Fin I.n := ⟨i.val, by simpa [word] using i.isLt⟩
  let v : Fin I.n := ⟨j.val, by simpa [word] using j.isLt⟩
  have hu : π u = π c := by simpa [word, u, List.get_eq_getElem] using hi
  have hv : π v = π d := by simpa [word, v, List.get_eq_getElem] using hj
  have he : u.val + 1 = v.val := hij
  rwa [π.injective hu, π.injective hv] at he

/-- The tape selector returns precisely the first two actual receipt minima. -/
theorem openingPairAt_eq_opener_second (I : Instance) (π : Order I) (b : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) :
    openingPairAt b.val (taggedRun I.size [] (word I π)) =
      some (π (binOpener I π b), π (binSecond I π b hb)) := by
  let p (j : Fin I.n) : Bool := decide (destAt I π j = b.val)
  let L := (List.finRange I.n).filter p
  let c := binOpener I π b
  let d := binSecond I π b hb
  have hmem (i) : i ∈ L ↔ i ∈ receipts I π b.val I.n := by
    simp [L, p, i.isLt, eq_comm]
  have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_finRange I.n).filter _
  have hc : c ∈ L := (hmem c).mpr (binOpener_mem I π b)
  have hd' := Finset.mem_erase.mp (binSecond_mem_erase I π b hb)
  have hd : d ∈ L := (hmem d).mpr hd'.2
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
  unfold openingPairAt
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
        · have h : v ∈ (receipts I π b.val I.n).erase c :=
            Finset.mem_erase.mpr ⟨hvc, (hmem v).mp (by rw [hL, ht]; simp)⟩
          exact Finset.min'_le _ _ h
      simp only [List.map_cons, hu, hv]
      rfl

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- Transport the labelled tape formulation of (iii) to the clock/row fields.
The input is the exact signature of `AdjacentOpeningPairs` at the same
trace and assignment. -/
theorem adjacentPairFields_of_tape
    (h : ∀ q (a b : Label I), openingPairAt q (taggedRun I.size [] (word I π)) = some (a, b) →
      Adjacent a b (word I π) ∧ s.assignment a ≠ s.assignment b)
    (b : Fin (bins I π)) (hb : (receipts I π b.val I.n).card ≠ 1) :
    (binOpener I π b).val + 1 = (binSecond I π b hb).val ∧
    s.assignment (π (binOpener I π b)) ≠ s.assignment (π (binSecond I π b hb)) := by
  obtain ⟨ha, hr⟩ := h _ _ _ (openingPairAt_eq_opener_second I π b hb)
  exact ⟨adjacent_word_clock I π ha, hr⟩

/-- Use simultaneous (i), (ii), tape (iii), and (v); the pending (iv)
condition is an explicit clock/row premise on this same selection. -/
theorem normalizedClassTrace_of_tape
    (hi : SingletonSuffix I π) (hii : RefusedReceiptSingleton I π)
    (hiii : ∀ q (a b : Label I), openingPairAt q (taggedRun I.size [] (word I π)) = some (a, b) →
      Adjacent a b (word I π) ∧ s.assignment a ≠ s.assignment b)
    (hiv : s.ClassOpeningTriples) (hv : LaterRefusal I π) : s.NormalizedClassTrace :=
  ⟨hi, hii, s.adjacentPairFields_of_tape hiii, hiv, hv⟩

end ClassSelection
end BFAbsolute.DosaSgall
