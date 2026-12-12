import BFAbsolute.Head.DosaSgallClassesWeight
import BFAbsolute.Head.DosaSgallNormalizeFirst
import BFAbsolute.Head.DosaSgallNormalizeLast
import BFAbsolute.Head.DosaSgallStructureD2
import Mathlib.Data.Finset.Sort

/-! Actual regular/freaky classification and the normalization-to-edge bridge. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- Position of the third receipt, expressed by the full receipt set just
before it, not by an externally supplied rank or a fictitious prefix. -/
def IsThirdReceipt (b : Fin (bins I π)) (h : (receipts I π b.val I.n).card ≠ 1)
    (j : Fin I.n) : Prop :=
  finalDest I π j = b ∧
    receipts I π b.val j.val = {binOpener I π b, binSecond I π b h}

/-- Condition (iv) on the actual third receipt and chosen packing. Equal bin
counts after the opener and just before the third receipt express that no
other bin opened in between. -/
def ClassOpeningTriples : Prop :=
  ∀ b (h : (receipts I π b.val I.n).card ≠ 1) j,
    IsThirdReceipt b h j → I.size (π (binOpener I π b)) ≤ 1 / 2 →
    (stateAfter I π j.val).length = b.val + 1 →
    (binSecond I π b h).val + 1 = j.val ∧
    s.assignment (π (binOpener I π b)) ≠ s.assignment (π (binSecond I π b h)) ∧
    s.assignment (π (binOpener I π b)) ≠ s.assignment (π j) ∧
    s.assignment (π (binSecond I π b h)) ≠ s.assignment (π j)

/-- The five Appendix C conditions on this actual order and the same chosen
optimum. The pair/triple conditions are actual clock and row statements. -/
structure NormalizedClassTrace (s : ClassSelection I π) : Prop where
  singletonSuffix : SingletonSuffix I π
  refusedSingleton : RefusedReceiptSingleton I π
  adjacentPair : ∀ b (h : (receipts I π b.val I.n).card ≠ 1),
    (binOpener I π b).val + 1 = (binSecond I π b h).val ∧
    s.assignment (π (binOpener I π b)) ≠ s.assignment (π (binSecond I π b h))
  adjacentTriple : s.ClassOpeningTriples
  laterRefusal : LaterRefusal I π

/-- The exact (iii) portion needed for regular edges. -/
def AdjacentClassPairs (_s : ClassSelection I π) : Prop :=
  ∀ b (h : (receipts I π b.val I.n).card ≠ 1),
    (binOpener I π b).val + 1 = (binSecond I π b h).val

theorem NormalizedClassTrace.classPairs {s : ClassSelection I π} (h : s.NormalizedClassTrace) :
    s.AdjacentClassPairs := fun b hb => (h.adjacentPair b hb).1

theorem noFitsAfterLast_of_laterRefusal (h : LaterRefusal I π) : NoFitsAfterLast I π := by
  intro b k hk hmax j hkj
  apply h b k ?_ j hkj
  refine ⟨congrArg Fin.val hk, fun l hkl he => ?_⟩
  exact (not_lt_of_ge (hmax l (Fin.ext he))) hkl

/-- `G` is a previous common bin which fits the special common bin's second
receipt at the actual packing time. -/
def FreakyCompetitor (F G : Fin (bins I π)) : Prop :=
  s.specialBin = some F ∧ F ∈ s.commonBins ∧ G ∈ s.commonBins ∧ G < F ∧
    ∃ h : (receipts I π F.val I.n).card ≠ 1,
      ¬ RefusesAt I π G (binSecond I π F h)

noncomputable def freakyBins : Finset (Fin (bins I π)) := by
  classical
  exact s.commonBins.filter fun F => ∃ G, s.FreakyCompetitor F G

noncomputable def regularBins : Finset (Fin (bins I π)) := s.commonBins \ s.freakyBins

@[simp] theorem mem_freakyBins (F : Fin (bins I π)) :
    F ∈ s.freakyBins ↔ ∃ G, s.FreakyCompetitor F G := by
  classical
  unfold freakyBins
  rw [Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.choose_spec.2.1, h⟩⟩

theorem freakyBins_subset_common : s.freakyBins ⊆ s.commonBins :=
  fun b hb => ((s.mem_freakyBins b).mp hb).choose_spec.2.1

theorem regularBins_subset_common : s.regularBins ⊆ s.commonBins := Finset.sdiff_subset

theorem freakyBins_subsingleton {F F' : Fin (bins I π)} (hf : F ∈ s.freakyBins)
    (hf' : F' ∈ s.freakyBins) : F = F' :=
  Option.some.inj (((s.mem_freakyBins F).mp hf).choose_spec.1.symm.trans
    ((s.mem_freakyBins F').mp hf').choose_spec.1)

theorem freakyBins_card_le_one : s.freakyBins.card ≤ 1 :=
  Finset.card_le_one.mpr (fun _ hb _ hc => s.freakyBins_subsingleton hb hc)

theorem competitor_regular {F G : Fin (bins I π)} (h : s.FreakyCompetitor F G) :
    G ∈ s.regularBins := by
  apply Finset.mem_sdiff.mpr
  refine ⟨h.2.2.1, fun hf => ?_⟩
  exact h.2.2.2.1.ne (s.freakyBins_subsingleton hf ((s.mem_freakyBins F).mpr ⟨G, h⟩))

theorem regular_freaky_disjoint : Disjoint s.regularBins s.freakyBins := Finset.sdiff_disjoint

theorem regular_freaky_union : s.regularBins ∪ s.freakyBins = s.commonBins :=
  Finset.sdiff_union_of_subset s.freakyBins_subset_common

theorem regular_freaky_card : s.regularBins.card + s.freakyBins.card = s.commonBins.card := by
  rw [← Finset.card_union_of_disjoint s.regular_freaky_disjoint, s.regular_freaky_union]

theorem classified_card : s.dedicatedBins.card + s.hugeFirstBins.card + s.bigBins.card +
    s.regularBins.card + s.freakyBins.card = bins I π := by
  rw [Nat.add_assoc (s.dedicatedBins.card + s.hugeFirstBins.card + s.bigBins.card), s.regular_freaky_card,
    ← s.hBins_card, s.classBins_card]

/-- The actual regular-bin chain in increasing opening rank. The index
cardinality is explicit so the same enumeration fits the `n+1` D.2 API. -/
noncomputable def regularChain {m : ℕ} (h : s.regularBins.card = m) :
    Fin m ↪o Fin (bins I π) := s.regularBins.orderEmbOfFin h

theorem regularChain_mem {m : ℕ} (h : s.regularBins.card = m) (i : Fin m) :
    s.regularChain h i ∈ s.regularBins := Finset.orderEmbOfFin_mem _ h i

theorem regularChain_map_univ {m : ℕ} (h : s.regularBins.card = m) :
    Finset.univ.map (s.regularChain h).toEmbedding = s.regularBins := Finset.map_orderEmbOfFin_univ _ h

theorem regularChain_index {m : ℕ} (h : s.regularBins.card = m) {b : Fin (bins I π)}
    (hb : b ∈ s.regularBins) : ∃ i : Fin m, s.regularChain h i = b := by
  have hm : b ∈ Finset.univ.map (s.regularChain h).toEmbedding := s.regularChain_map_univ h ▸ hb
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
  exact ⟨i, hi⟩

theorem adjacentPair_of_classPairs (h : s.AdjacentClassPairs) (b : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) :
    AdjacentOpeningPair I π b (binOpener I π b) (binSecond I π b hb) :=
  ⟨finalDest_binOpener I π b,
    Fin.ext (mem_receipts.mp (Finset.mem_of_mem_erase (binSecond_mem_erase I π b hb))).2.symm,
    (binOpener_opens I π b).2.symm, h b hb⟩

/-- A regular successor has a non-huge opener or its second receipt
strictly refuses each earlier common bin. This is exactly the special-bin
branch of the paper's definition. -/
theorem regular_opening_refusal_branch {a b : Fin (bins I π)}
    (ha : a ∈ s.commonBins) (hb : b ∈ s.regularBins) (hab : a < b)
    (hn : (receipts I π b.val I.n).card ≠ 1) :
    I.size (π (binOpener I π b)) ≤ 1 / 2 ∨ RefusesAt I π a (binSecond I π b hn) := by
  have hb' := s.regularBins_subset_common hb
  rcases ((s.mem_commonBins b).mp hb').2.1 with hs | hF
  · exact Or.inl hs
  · apply Or.inr
    by_contra hfit
    exact (Finset.mem_sdiff.mp hb).2 ((s.mem_freakyBins b).mpr ⟨a, hF, hb', ha, hab, hn, hfit⟩)

/-- Any earlier common bin and later regular bin form an actual Appendix D.1
edge; the predecessor need not itself be regular. -/
theorem d1Edge_of_common_regular (h : s.AdjacentClassPairs) {a b : Fin (bins I π)}
    (ha : a ∈ s.commonBins) (hb : b ∈ s.regularBins) (hab : a < b) :
    ∃ c d, D1Edge I π a b c d := by
  have hc := (s.mem_commonBins b).mp (s.regularBins_subset_common hb)
  refine ⟨binOpener I π b, binSecond I π b hc.1, s.adjacentPair_of_classPairs h b hc.1, ?_,
    s.regular_opening_refusal_branch ha hb hab hc.1, ((s.mem_commonBins a).mp ha).2.2, hc.2.2⟩
  unfold IsOpenAt
  rwa [(binOpener_opens I π b).2]

/-- The regular chain satisfies every ordered edge premise of D.2. Its
remaining reservation premise is the actual non-small receipt condition
from Definition 4.9(i). -/
theorem d2Trace_of_paid_two (h : s.AdjacentClassPairs) {n : ℕ} (hc : s.regularBins.card = n + 1)
    (E : Finset (Fin I.n))
    (hpaid : ∀ i : Fin n, ∃ u v, u ≠ v ∧
      u ∈ d1Medium I π (s.regularChain hc i.succ) \ E ∧
      v ∈ d1Medium I π (s.regularChain hc i.succ) \ E) :
    D2Trace I π (s.regularChain hc).toEmbedding E := by
  refine ⟨?_, hpaid⟩
  intro i j hij
  exact s.d1Edge_of_common_regular h (s.regularBins_subset_common (s.regularChain_mem hc i))
    (s.regularChain_mem hc j) ((s.regularChain hc).strictMono hij)

/-- Whenever both actual opening receipts of each successor are unreserved,
they supply the two eligible receipts without any further rank assumption. -/
theorem d2Trace_of_unreserved_openers (h : s.AdjacentClassPairs) {n : ℕ}
    (hc : s.regularBins.card = n + 1) (E : Finset (Fin I.n))
    (hfree : ∀ i : Fin n, let b := s.regularChain hc i.succ
      ∀ hb : (receipts I π b.val I.n).card ≠ 1,
        binOpener I π b ∉ E ∧ binSecond I π b hb ∉ E) :
    D2Trace I π (s.regularChain hc).toEmbedding E := by
  apply s.d2Trace_of_paid_two h hc E
  intro i
  let a := s.regularChain hc i.castSucc
  let b := s.regularChain hc i.succ
  have ha := s.regularBins_subset_common (s.regularChain_mem hc i.castSucc)
  have hb := s.regularChain_mem hc i.succ
  have hab : a < b := (s.regularChain hc).strictMono (by change i.val < i.val + 1; omega)
  have hb' := (s.mem_commonBins b).mp (s.regularBins_subset_common hb)
  let c := binOpener I π b
  let d := binSecond I π b hb'.1
  have hEdge : D1Edge I π a b c d := ⟨s.adjacentPair_of_classPairs h b hb'.1,
    by change a.val < (stateAfter I π c.val).length; rwa [(binOpener_opens I π b).2],
    s.regular_opening_refusal_branch ha hb hab hb'.1, ((s.mem_commonBins a).mp ha).2.2, hb'.2.2⟩
  have hm := d1_opening_nonsmall hEdge
  have hf := hfree i hb'.1
  exact ⟨c, d, (binOpener_lt_binSecond I π b hb'.1).ne,
    Finset.mem_sdiff.mpr ⟨hm.1, hf.1⟩, Finset.mem_sdiff.mpr ⟨hm.2, hf.2⟩⟩

/-- The unreserved D.2 trace is automatic from normalization and the
opening-order chain, even if there is only one regular bin. -/
theorem d2Trace_empty (h : s.AdjacentClassPairs) {n : ℕ} (hc : s.regularBins.card = n + 1) :
    D2Trace I π (s.regularChain hc).toEmbedding ∅ :=
  s.d2Trace_of_unreserved_openers h hc ∅ (by simp)

end ClassSelection
end BFAbsolute.DosaSgall
