import BFAbsolute.Tail.Observation
import BFAbsolute.Tail.Join
import BFAbsolute.Cut.Receipts

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section
namespace NearCell

variable {I : Instance} (e : NearCell I) (π : Order I)

private theorem core_iff (j : Fin I.n) : π j ∈ coreLabels I ↔ 1 / 4 < I.size (π j) := by
  unfold coreLabels rowCore
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

private def itemBill (j : Fin I.n) : ℝ := 4 / 3 * I.size (π j) + e.arrivalWeight π j / 6

private theorem itemBill_nonneg (j : Fin I.n) : 0 ≤ e.itemBill π j := by
  unfold itemBill
  linarith only [I.size_pos (π j), e.arrivalWeight_nonneg π j]

/-- The marked sizes pay exactly the discounts in the signed weight. -/
private theorem itemBill_core (j : Fin I.n) (hj : 1 / 4 < I.size (π j)) :
    1 / 2 ≤ e.itemBill π j ∧ (1 / 2 < I.size (π j) → 1 ≤ e.itemBill π j) := by
  classical
  have hc := (core_iff π j).mpr hj
  change (_ ≤ 4 / 3 * I.size (π j) + _ / 6) ∧ (_ → _ ≤ 4 / 3 * I.size (π j) + _ / 6)
  simp only [arrivalWeight, dif_pos hc, coreWeight, correction]
  let w : ℝ := 1 + ((if π j ∈ largeLabels I then 1 else 0) -
    4 / 3 * (if π j ∈ e.volumeLarge then 1 else 0) - 2 / 3 * (if π j ∈ e.volumeMedium then 1 else 0))
  change 1 / 2 ≤ 4 / 3 * I.size (π j) + w / 6 ∧ (1 / 2 < I.size (π j) → 1 ≤ 4 / 3 * I.size (π j) + w / 6)
  dsimp only [w]
  by_cases hm : π j ∈ e.volumeMedium
  · have hs := e.volumeMedium_size hm
    have hL : π j ∉ largeLabels I := by
      intro h
      have hh := (Finset.mem_filter.mp h).2
      exact (not_lt_of_ge hs.1.2) hh
    have hl : π j ∉ e.volumeLarge := fun h => hL (e.volumeLarge_sub h)
    constructor
    · simp only [if_neg hL, if_neg hl, if_pos hm]
      linarith only [hs.2]
    · intro h
      exact ((not_lt_of_ge hs.1.2) h).elim
  · by_cases hl : π j ∈ e.volumeLarge
    · have hL := e.volumeLarge_sub hl
      have hs := e.volumeLarge_strict hl
      simp only [if_pos hL, if_pos hl, if_neg hm]
      exact ⟨by linarith only [hs], fun _ => by linarith only [hs]⟩
    · by_cases hL : π j ∈ largeLabels I
      · have hs := (Finset.mem_filter.mp hL).2
        simp only [if_pos hL, if_neg hl, if_neg hm]
        exact ⟨by linarith only [hs], fun h => by linarith only [h]⟩
      · have hn : ¬ 1 / 2 < I.size (π j) := fun h => hL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        constructor
        · simp only [if_neg hL, if_neg hl, if_neg hm]
          linarith only [hj]
        · exact fun h => (hn h).elim

private def later : ℕ := max (cutTime I π (1 / 4)) (e.observation π)

private theorem later_le : e.later π ≤ I.n := max_le (cutTime_le I π _) (e.observation_le π)

private def old (b : Fin (bins I π)) : Prop := b.val < (stateAfter I π (e.later π)).length

private def finalLoad (b : Fin (bins I π)) : ℝ := load (stateAfter I π I.n) b.val

private theorem finalLoad_pos (b : Fin (bins I π)) : 0 < finalLoad π b :=
  load_pos_of_lt I π I.n b.val b.isLt

private theorem pair_final (b c : Fin (bins I π)) (hbc : b ≠ c) :
    1 < finalLoad π b + finalLoad π c := by
  unfold finalLoad
  rw [load_eq_get _ b, load_eq_get _ c]
  exact pair_load_gt_one I π I.n le_rfl b c hbc

private theorem load_le_final (t : ℕ) (ht : t ≤ I.n) (b : Fin (bins I π)) :
    load (stateAfter I π t) b.val ≤ finalLoad π b := by
  unfold finalLoad
  rw [load_eq_sum_receipts I π _ _ ht, load_eq_sum_receipts I π _ _ le_rfl]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_receipts.mpr ⟨j.isLt, (mem_receipts.mp hj).2⟩)
    (fun j _ _ => (I.size_pos (π j)).le)

private theorem old_bad_unique (hg : ¬ e.HasGuard π) (b c : Fin (bins I π))
    (hb : e.old π b) (hc : e.old π c)
    (hbl : finalLoad π b ≤ 3 / 4) (hcl : finalLoad π c ≤ 3 / 4) : b = c := by
  by_cases ho : cutTime I π (1 / 4) ≤ e.observation π
  · have he : e.later π = e.observation π := max_eq_right ho
    unfold old at hb hc
    rw [he] at hb hc
    have hl (i : Fin (bins I π)) (hi : i.val < (stateAfter I π (e.observation π)).length)
        (hf : finalLoad π i ≤ 3 / 4) : load (stateAfter I π (e.observation π)) i.val ≤ 1 / 2 := by
      apply le_of_not_gt
      intro hp
      exact hg ⟨ho, i.val, hi, hp, hf⟩
    by_contra hne
    let i : Fin (stateAfter I π (e.observation π)).length := ⟨b.val, hb⟩
    let j : Fin (stateAfter I π (e.observation π)).length := ⟨c.val, hc⟩
    have hij : i ≠ j := fun he => hne (Fin.ext (show i.val = j.val from congrArg Fin.val he))
    have h := pair_load_gt_one I π _ (e.observation_le π) i j hij
    rw [← load_eq_get _ i, ← load_eq_get _ j] at h
    exact (not_lt_of_ge (by linarith only [hl b hb hbl, hl c hc hcl])) h
  · have he : e.later π = cutTime I π (1 / 4) := max_eq_left (le_of_not_ge ho)
    unfold old at hb hc
    rw [he] at hb hc
    have hz : cutTime I π (1 / 4) ≠ 0 := by
      intro hz
      rw [hz] at hb
      simp [stateAfter, runFrom] at hb
    obtain ⟨j, ht, hs, hp⟩ := cutTime_nonempty I π _ hz
    have hd (i : Fin (bins I π)) (hi : i.val < (stateAfter I π (cutTime I π (1 / 4))).length)
        (hf : finalLoad π i ≤ 3 / 4) : i.val = destAt I π j := by
      by_contra hne
      let k : Fin (stateAfter I π (cutTime I π (1 / 4))).length := ⟨i.val, hi⟩
      have hk := cut_other_load I π _ j ht hs hp k hne
      rw [← load_eq_get _ k] at hk
      have hle := load_le_final π _ (cutTime_le I π (1 / 4)) i
      change 1 - 1 / 4 < load (stateAfter I π (cutTime I π (1 / 4))) i.val at hk
      linarith only [hk, hle, hf]
    exact Fin.ext ((hd b hb hbl).trans (hd c hc hcl).symm)

private theorem after_later_of_new (b : Fin (bins I π)) (hb : ¬ e.old π b) (j : Fin I.n)
    (hj : j ∈ receipts I π b.val I.n) : e.later π ≤ j.val := by
  by_contra! ht
  have hd := destAt_lt I π j
  have he := (mem_receipts.mp hj).2
  have h := length_mono_between I π (show j.val + 1 ≤ e.later π by omega) (e.later_le π)
  apply hb
  unfold old
  omega

private def chargedArrival (j : Fin I.n) : ℝ :=
  if e.observation π ≤ j.val then e.arrivalWeight π j else 0

private theorem chargedArrival_nonneg (j : Fin I.n) : 0 ≤ e.chargedArrival π j := by
  unfold chargedArrival
  split
  · exact e.arrivalWeight_nonneg π j
  · exact le_rfl

private def binCharge (b : Fin (bins I π)) : ℝ :=
  ∑ j ∈ receipts I π b.val I.n, e.chargedArrival π j

private theorem binCharge_nonneg (b : Fin (bins I π)) : 0 ≤ e.binCharge π b :=
  Finset.sum_nonneg fun j _ => e.chargedArrival_nonneg π j

private theorem new_paid (b : Fin (bins I π)) (hb : ¬ e.old π b) :
    1 ≤ 4 / 3 * finalLoad π b + e.binCharge π b / 6 + (if finalLoad π b ≤ 1 / 2 then 1 / 2 else 0) := by
  classical
  let s := receipts I π b.val I.n
  have he : 4 / 3 * finalLoad π b + e.binCharge π b / 6 = ∑ j ∈ s, e.itemBill π j := by
    unfold finalLoad binCharge
    rw [load_eq_sum_receipts I π _ _ le_rfl]
    change 4 / 3 * (∑ j ∈ s, _) + (∑ j ∈ s, _) / 6 = _
    have ho (j : Fin I.n) (hj : j ∈ s) : e.chargedArrival π j = e.arrivalWeight π j :=
      if_pos ((le_max_right _ _).trans (e.after_later_of_new π b hb j hj))
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => by rw [ho j hj]; rfl)
  rw [he]
  have hn : (stateAfter I π (cutTime I π (1 / 4))).length ≤ b.val := by
    have h := length_mono_between I π (le_max_left _ _) (e.later_le π)
    exact h.trans (Nat.le_of_not_gt hb)
  obtain ⟨j, hj, hjcore, _⟩ := new_first_core I π (1 / 4) b.val hn b.isLt
  change j ∈ s at hj
  have hJ := e.itemBill_core π j hjcore
  have hjs : e.itemBill π j ≤ ∑ i ∈ s, e.itemBill π i :=
    Finset.single_le_sum (fun i _ => e.itemBill_nonneg π i) hj
  by_cases hh : 1 / 2 < I.size (π j)
  · have hp := hJ.2 hh
    split <;> linarith only [hp, hjs]
  · by_cases h₂ : ∃ i ∈ s, i ≠ j ∧ 1 / 4 < I.size (π i)
    · obtain ⟨i, hi, hne, hicore⟩ := h₂
      have hsub : ({i, j} : Finset (Fin I.n)) ⊆ s := by simp [Finset.insert_subset_iff, hi, hj]
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => e.itemBill_nonneg π k)
      rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hsum
      have hi' := (e.itemBill_core π i hicore).1
      split <;> linarith only [hJ.1, hi', hsum]
    · have hp : binUnits I π (1 / 4) b.val I.n < 2 := by
        unfold binUnits
        change (∑ i ∈ s, _) < _
        rw [Finset.sum_eq_single j]
        · simp only [priceUnits, if_neg (not_le.mpr hjcore), if_pos (le_of_not_gt hh)]
          omega
        · intro i hi hne
          have hd : I.size (π i) ≤ 1 / 4 := le_of_not_gt (fun hc => h₂ ⟨i, hi, hne, hc⟩)
          rw [priceUnits, if_pos hd]
        · exact fun h => (h hj).elim
      obtain ⟨i, _, hi, _, hl⟩ := new_bare_medium_of_units_lt_two I π (1 / 4) b.val hn b.isLt hp
      have hhalf : finalLoad π b ≤ 1 / 2 := hl.trans_le hi
      rw [if_pos hhalf]
      linarith only [hJ.1, hjs]

private theorem sum_finalLoad : (∑ b : Fin (bins I π), finalLoad π b) = volume I := by
  rw [← final_sum_eq_volume I π, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [bins]
  · intro b hb hb'
    rw [List.getElem_ofFn]
    exact load_eq_get _ ⟨b, hb'⟩

private theorem sum_binCharge : (∑ b : Fin (bins I π), e.binCharge π b) = e.suffixWeight π := by
  classical
  let d (j : Fin I.n) : Fin (bins I π) :=
    ⟨destAt I π j, (destAt_lt I π j).trans_le (length_mono_between I π (Nat.succ_le_of_lt j.isLt) le_rfl)⟩
  have he (b : Fin (bins I π)) : receipts I π b.val I.n = Finset.univ.filter (fun j => d j = b) := by
    ext j
    simp only [mem_receipts, j.isLt, true_and, Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  have hs : (∑ b : Fin (bins I π), e.binCharge π b) = ∑ j : Fin I.n, e.chargedArrival π j := by
    simp only [binCharge, he]
    exact Finset.sum_fiberwise Finset.univ d _
  rw [hs, e.suffixWeight_eq_sum_arrivalWeight π, suffixArrivals, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases ht : e.observation π ≤ j.val <;> by_cases hc : π j ∈ coreLabels I <;>
    simp [chargedArrival, arrivalWeight, ht, hc]

/-- ABS-T-VOL: absent a guard, actual final volume and signed suffix weight pay for all BF bins. -/
theorem volume_bound (hg : ¬ e.HasGuard π) :
    (bins I π : ℝ) ≤ volumeCost (opt I : ℝ) (e.suffixWeight π) := by
  classical
  let oldBad := (Finset.univ : Finset (Fin (bins I π))).filter fun b => e.old π b ∧ finalLoad π b ≤ 3 / 4
  let newLight := (Finset.univ : Finset (Fin (bins I π))).filter fun b => ¬ e.old π b ∧ finalLoad π b ≤ 1 / 2
  have hOld : oldBad.card ≤ 1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    obtain ⟨hbo, hbl⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨hco, hcl⟩ := (Finset.mem_filter.mp hc).2
    exact e.old_bad_unique π hg b c hbo hco hbl hcl)
  have hNew : newLight.card ≤ 1 := Finset.card_le_one.mpr (by
    intro b hb c hc
    by_contra hne
    have h := pair_final π b c hne
    have hb' := (Finset.mem_filter.mp hb).2.2
    have hc' := (Finset.mem_filter.mp hc).2.2
    linarith only [h, hb', hc'])
  let a : ℝ := if newLight.Nonempty then 1 / 3 else 1
  have ha : 0 ≤ a := by dsimp [a]; split <;> norm_num
  have hlocal (b : Fin (bins I π)) (_ : b ∈ Finset.univ) :
      (1 : ℝ) ≤ 4 / 3 * finalLoad π b + e.binCharge π b / 6 +
        (if b ∈ oldBad then a else 0) + (if b ∈ newLight then 1 / 2 else 0) := by
    have hch := e.binCharge_nonneg π b
    by_cases hb : e.old π b
    · have hn : b ∉ newLight := by simp [newLight, hb]
      rw [if_neg hn, add_zero]
      by_cases hb' : b ∈ oldBad
      · rw [if_pos hb']
        by_cases h : newLight.Nonempty
        · obtain ⟨c, hc⟩ := h
          obtain ⟨hco, hcl⟩ := (Finset.mem_filter.mp hc).2
          have hne : b ≠ c := fun hbc => hco (hbc ▸ hb)
          have hp := pair_final π b c hne
          rw [show a = 1 / 3 from if_pos ⟨c, hc⟩]
          linarith only [hp, hcl, hch]
        · rw [show a = 1 from if_neg h]
          linarith only [finalLoad_pos π b, hch]
      · have ht : 3 / 4 < finalLoad π b := lt_of_not_ge (fun h => hb' (by simp [oldBad, hb, h]))
        rw [if_neg hb', add_zero]
        linarith only [ht, hch]
    · have ho : b ∉ oldBad := by simp [oldBad, hb]
      rw [if_neg ho, add_zero]
      simpa only [newLight, Finset.mem_filter, Finset.mem_univ, true_and, hb, not_false_eq_true] using e.new_paid π b hb
  have hsum := Finset.sum_le_sum hlocal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
  rw [sum_finalLoad, e.sum_binCharge π, ← Finset.sum_filter, ← Finset.sum_filter] at hsum
  have holdSum : (∑ _ ∈ Finset.univ.filter (fun b => b ∈ oldBad), a) = (oldBad.card : ℝ) * a := by simp
  have hnewSum : (∑ _ ∈ Finset.univ.filter (fun b => b ∈ newLight), (1 / 2 : ℝ)) = (newLight.card : ℝ) * (1 / 2) := by simp
  rw [holdSum, hnewSum] at hsum
  have hOld' : (oldBad.card : ℝ) ≤ 1 := by exact_mod_cast hOld
  have hNew' : (newLight.card : ℝ) ≤ 1 := by exact_mod_cast hNew
  have hbills : (oldBad.card : ℝ) * a + (newLight.card : ℝ) * (1 / 2) ≤ 1 := by
    by_cases h : newLight.Nonempty
    · rw [show a = 1 / 3 from if_pos h]
      linarith only [hOld', hNew']
    · rw [show a = 1 from if_neg h, Finset.not_nonempty_iff_eq_empty.mp h]
      simpa using hOld'
  unfold volumeCost
  linarith only [hsum, hbills, volume_le_opt I]

end NearCell
end
end BFAbsolute.Tail
