import BFAbsolute.Head.DosaSgallStructureVolume
import BFAbsolute.Head.DosaSgallClassesRegular

/-! Instantiate 4.4(iv)–(v) for the actual paper classes and chosen optimum. -/

namespace BFAbsolute.DosaSgall.ClassSelection

open BFShared BFAbsolute.Cut
open scoped BigOperators

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

private theorem volume_row_pair {u v : Label I} (h : s.assignment u = s.assignment v)
    (hne : u ≠ v) : I.size u + I.size v ≤ 1 := by
  classical
  have hsub : ({u, v} : Finset (Label I)) ⊆ Finset.univ.filter (fun z => s.assignment z = s.assignment u) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h]
  have hm := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun z _ _ => (I.size_pos z).le)
  rw [Finset.sum_pair hne] at hm
  exact hm.trans (s.feasible (s.assignment u))

/-- Materialize the classified pair and the actual offline row capacity of
an exceptional huge opener, when one exists. -/
theorem d44OpeningPair_canonical (hn : s.AdjacentClassPairs) {b : Fin (bins I π)}
    (hb : b ∈ s.bigBins ∨ b ∈ s.commonBins) (hns : (receipts I π b.val I.n).card ≠ 1) :
    D44OpeningPair I π b (binOpener I π b) (binSecond I π b hns) := by
  have he : I.size (π (binOpener I π b)) ≤ 1 / 2 ∨ s.specialBin = some b :=
    hb.elim (fun h => ((s.mem_bigBins b).mp h).2.1) (fun h => ((s.mem_commonBins b).mp h).2.1)
  refine ⟨s.adjacentPair_of_classPairs hn b hns, ?_⟩
  rcases he with hsmall | hspecial
  · exact Or.inl hsmall
  · obtain ⟨D, j, hD, hrow⟩ := s.small_of_f1 _ ((s.specialBin_eq_some_iff b).mp hspecial)
    have hhuge := s.f1_huge _ ((s.specialBin_eq_some_iff b).mp hspecial)
    have hne : π j ≠ π (binOpener I π b) := by
      intro hh
      linarith [hD.2, congrArg I.size hh]
    exact Or.inr ⟨D, j, hD, volume_row_pair s hrow hne⟩

theorem d44OpeningPair_of_big_or_common (hn : s.AdjacentClassPairs) {b : Fin (bins I π)}
    (hb : b ∈ s.bigBins ∨ b ∈ s.commonBins) : ∃ c d, D44OpeningPair I π b c d := by
  have hns := hb.elim (fun h => ((s.mem_bigBins b).mp h).1) (fun h => ((s.mem_commonBins b).mp h).1)
  exact ⟨_, _, s.d44OpeningPair_canonical hn hb hns⟩

/-- The optional unique member of the actual freaky class. -/
noncomputable def volumeFreakyBin : Option (Fin (bins I π)) := by
  classical
  exact if h : s.freakyBins.Nonempty then some h.choose else none

theorem volumeFreakyBin_eq_some_iff (b : Fin (bins I π)) : s.volumeFreakyBin = some b ↔ b ∈ s.freakyBins := by
  classical
  unfold volumeFreakyBin
  split
  · rename_i h
    constructor
    · intro he
      exact Option.some.inj he ▸ h.choose_spec
    · intro hb
      exact congrArg some (s.freakyBins_subsingleton h.choose_spec hb)
  · rename_i h
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The abstract volume geometry is supplied by the actual paper classes. -/
theorem d44Classes_of_classPairs (hn : s.AdjacentClassPairs) :
    D44Classes I π s.commonBins s.bigBins s.volumeFreakyBin := by
  refine ⟨fun b hb => ((s.mem_commonBins b).mp hb).2.2, fun b hb => ((s.mem_bigBins b).mp hb).2.2,
    ?_, ?_⟩
  · intro b hb hnot
    have hp := (s.mem_commonBins b).mp hb
    refine ⟨_, _, s.d44OpeningPair_canonical hn (Or.inr hb) hp.1, fun hsome => ?_⟩
    cases hf : s.volumeFreakyBin with
    | none => simp [hf] at hsome
    | some F =>
      have hF := (s.volumeFreakyBin_eq_some_iff F).mp hf
      obtain ⟨G, hG⟩ := (s.mem_freakyBins F).mp hF
      have hne : s.specialBin ≠ some b := by
        intro hb'
        have heq := Option.some.inj (hG.1.symm.trans hb')
        exact hnot (heq ▸ hf)
      exact hp.2.1.resolve_right hne
  · intro F hF
    have hF' := (s.volumeFreakyBin_eq_some_iff F).mp hF
    obtain ⟨G, hG⟩ := (s.mem_freakyBins F).mp hF'
    have hnc := ((s.mem_commonBins F).mp hG.2.1).1
    exact ⟨binOpener I π F, binSecond I π F hnc, s.adjacentPair_of_classPairs hn F hnc,
      s.f1_huge _ ((s.specialBin_eq_some_iff F).mp hG.1)⟩

/-- Actual class form of Lemma 4.4(iv), including arbitrary earlier bins. -/
theorem light_before_actual (hn : s.AdjacentClassPairs) (hlast : NoFitsAfterLast I π)
    {a b : Fin (bins I π)} (hb : b ∈ s.bigBins ∨ b ∈ s.commonBins) (hab : a < b)
    {x : ℝ} (hload : bfLoad I π b = 2 / 3 - 2 * x) : 2 / 3 + x < bfLoad I π a := by
  obtain ⟨c, d, hp⟩ := s.d44OpeningPair_of_big_or_common hn hb
  exact d44_light_before hlast hp hab hload

theorem light_after_actual (hn : s.AdjacentClassPairs) (hlast : NoFitsAfterLast I π)
    {a b : Fin (bins I π)} (hb : b ∈ s.bigBins ∨ b ∈ s.commonBins) (hab : a < b)
    {x : ℝ} (hload : bfLoad I π a = 2 / 3 - 2 * x) : 2 / 3 + 4 * x < bfLoad I π b := by
  obtain ⟨c, d, hp⟩ := s.d44OpeningPair_of_big_or_common hn hb
  exact d44_light_after hlast hp hab hload

/-- Actual class form of Lemma 4.4(v) from normalization (iii) and (v). -/
theorem common_big_subset_volume (hn : s.AdjacentClassPairs) (hlast : NoFitsAfterLast I π)
    (S : Finset (Fin (bins I π))) (hS : S ⊆ s.commonBins ∪ s.bigBins)
    (h3 : 3 ≤ (S ∩ s.commonBins).card) : (2 / 3 : ℝ) * S.card < ∑ b ∈ S, bfLoad I π b :=
  d44_common_big_subset_volume hlast (s.d44Classes_of_classPairs hn) S hS h3

/-- Interface for the seven-bin volume argument: three regular bins suffice,
while the chosen subset may include a freaky bin alongside the big bins. -/
theorem regular_big_subset_volume (hn : s.AdjacentClassPairs) (hlast : NoFitsAfterLast I π)
    (S : Finset (Fin (bins I π))) (hS : S ⊆ s.commonBins ∪ s.bigBins)
    (h3 : 3 ≤ (S ∩ s.regularBins).card) : (2 / 3 : ℝ) * S.card < ∑ b ∈ S, bfLoad I π b := by
  apply s.common_big_subset_volume hn hlast S hS
  exact h3.trans (Finset.card_le_card (Finset.inter_subset_inter (fun _ h => h) s.regularBins_subset_common))

end BFAbsolute.DosaSgall.ClassSelection
