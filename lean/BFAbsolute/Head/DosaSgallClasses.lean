import BFAbsolute.Head.DosaSgallBFWeight
import BFAbsolute.Head.DosaSgallTrace

/-! The four actual BF-bin classes of Dósa–Sgall §4. The selected optimum
is part of the designation of `f₁`; no violating inequality is needed here. -/

namespace BFAbsolute.DosaSgall

open BFShared BFAbsolute.Cut
open scoped BigOperators

/-- The final receipt set of any actual opening-order rank is nonempty. -/
theorem class_receipts_nonempty (I : Instance) (π : Order I) (b : Fin (bins I π)) :
    (receipts I π b.val I.n).Nonempty := by
  by_contra hn
  have hp := load_pos_of_lt I π I.n b.val b.isLt
  rw [load_eq_sum_receipts I π _ _ le_rfl, Finset.not_nonempty_iff_eq_empty.mp hn,
    Finset.sum_empty] at hp
  exact (lt_irrefl _ hp)

/-- The first receipt of the actual bin, in arrival-index order. -/
noncomputable def binOpener (I : Instance) (π : Order I) (b : Fin (bins I π)) : Fin I.n :=
  (receipts I π b.val I.n).min' (class_receipts_nonempty I π b)

theorem binOpener_mem (I : Instance) (π : Order I) (b : Fin (bins I π)) :
    binOpener I π b ∈ receipts I π b.val I.n := Finset.min'_mem _ _

theorem binOpener_le (I : Instance) (π : Order I) (b : Fin (bins I π)) {j : Fin I.n}
    (hj : j ∈ receipts I π b.val I.n) : binOpener I π b ≤ j := Finset.min'_le _ _ hj

@[simp] theorem finalDest_binOpener (I : Instance) (π : Order I) (b : Fin (bins I π)) :
    finalDest I π (binOpener I π b) = b :=
  Fin.ext (mem_receipts.mp (binOpener_mem I π b)).2.symm

theorem binOpener_opens (I : Instance) (π : Order I) (b : Fin (bins I π)) :
    let j := binOpener I π b
    target (stateAfter I π j.val) (I.size (π j)) = none ∧
      (stateAfter I π j.val).length = b.val := by
  let j := binOpener I π b
  have hj : destAt I π j = b.val := (mem_receipts.mp (binOpener_mem I π b)).2.symm
  have he : receipts I π b.val j.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hij, hb⟩ := mem_receipts.mp hi
    exact (not_lt_of_ge (binOpener_le I π b (mem_receipts.mpr ⟨i.isLt, hb⟩))) hij
  have hz : load (stateAfter I π j.val) b.val = 0 := by
    rw [load_eq_sum_receipts I π _ _ j.isLt.le, he, Finset.sum_empty]
  let s := stateAfter I π j.val
  let x := I.size (π j)
  have hidx : targetIndex s x = b.val := hj
  change target s x = none ∧ s.length = b.val
  cases ht : target s x with
  | none => exact ⟨rfl, by simpa [targetIndex, ht] using hidx⟩
  | some i =>
    have hi : i.val = b.val := by simpa [targetIndex, ht] using hidx
    have hp := load_pos_of_lt I π j.val b.val (hi ▸ i.isLt)
    rw [hz] at hp
    exact (lt_irrefl _ hp).elim

/-- The typed ranks agree with the chronological order of their openers. -/
theorem binOpener_strictMono (I : Instance) (π : Order I) : StrictMono (binOpener I π) := by
  intro b c hbc
  by_contra! hcb
  have hm := length_mono_between I π (show (binOpener I π c).val ≤ (binOpener I π b).val from hcb)
    (binOpener I π b).isLt.le
  rw [(binOpener_opens I π c).2, (binOpener_opens I π b).2] at hm
  exact (not_le_of_gt hbc) hm

/-- The second receipt exists exactly when the actual bin has more than one
receipt (its receipt set is already known to be nonempty). -/
noncomputable def binSecond (I : Instance) (π : Order I) (b : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) : Fin I.n :=
  ((receipts I π b.val I.n).erase (binOpener I π b)).min' (by
    apply Finset.card_pos.mp
    have h := Finset.card_erase_add_one (binOpener_mem I π b)
    omega)

theorem binSecond_mem_erase (I : Instance) (π : Order I) (b : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) :
    binSecond I π b hb ∈ (receipts I π b.val I.n).erase (binOpener I π b) := Finset.min'_mem _ _

theorem binOpener_lt_binSecond (I : Instance) (π : Order I) (b : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) : binOpener I π b < binSecond I π b hb := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (binSecond_mem_erase I π b hb)
  exact lt_of_le_of_ne (binOpener_le I π b hm) hne.symm

/-- At the time of the second receipt, the only previous receipt was the
opener. The arrival gap is arbitrary. -/
theorem receipts_before_binSecond (I : Instance) (π : Order I) (b : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) :
    receipts I π b.val (binSecond I π b hb).val = {binOpener I π b} := by
  ext i
  rw [mem_receipts, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hi⟩
    by_contra hne
    have him : i ∈ (receipts I π b.val I.n).erase (binOpener I π b) :=
      Finset.mem_erase.mpr ⟨hne, mem_receipts.mpr ⟨i.isLt, hi⟩⟩
    have hmin : binSecond I π b hb ≤ i := Finset.min'_le _ _ him
    exact (not_lt_of_ge hmin) hlt
  · rintro rfl
    exact ⟨binOpener_lt_binSecond I π b hb, (mem_receipts.mp (binOpener_mem I π b)).2⟩

/-- A non-huge opener and the second receipt both strictly fail to fit into
any bin opened earlier, at their respective arrival times. This is the
actual-trace use of Lemma 2.1(ii), not an adjacency assumption. -/
theorem binOpeningPair_refused (I : Instance) (π : Order I) (b c : Fin (bins I π))
    (hb : (receipts I π b.val I.n).card ≠ 1) (hc : c < b)
    (hx : I.size (π (binOpener I π b)) ≤ 1 / 2) :
    let j := binOpener I π b
    let k := binSecond I π b hb
    (1 < load (stateAfter I π j.val) c.val + I.size (π j)) ∧
      (1 < load (stateAfter I π k.val) c.val + I.size (π k)) := by
  let j := binOpener I π b
  let k := binSecond I π b hb
  obtain ⟨ht, hs⟩ := binOpener_opens I π b
  let c₁ : Fin (stateAfter I π j.val).length := ⟨c.val, hs.symm ▸ hc⟩
  have hjk : j.val + 1 ≤ k.val := binOpener_lt_binSecond I π b hb
  have hopen : b.val < (stateAfter I π (j.val + 1)).length := by
    have hd := (mem_receipts.mp (binOpener_mem I π b)).2
    rw [hd]
    exact destAt_lt I π j
  have hpresent := hopen.trans_le (length_mono_between I π hjk k.isLt.le)
  let i : Fin (stateAfter I π k.val).length := ⟨b.val, hpresent⟩
  let c₂ : Fin (stateAfter I π k.val).length := ⟨c.val, lt_trans hc hpresent⟩
  have hik : destAt I π k = b.val :=
    (mem_receipts.mp (Finset.mem_of_mem_erase (binSecond_mem_erase I π b hb))).2.symm
  have htarget : target (stateAfter I π k.val) (I.size (π k)) = some i := by
    change targetIndex (stateAfter I π k.val) (I.size (π k)) = b.val at hik
    cases h : target (stateAfter I π k.val) (I.size (π k)) with
    | none =>
      have he : (stateAfter I π k.val).length = b.val := by simpa [targetIndex, h] using hik
      omega
    | some u =>
      have hu : u.val = b.val := by simpa [targetIndex, h] using hik
      exact congrArg some (Fin.ext hu)
  have hli : (stateAfter I π k.val).get i = I.size (π j) := by
    rw [← load_eq_get, load_eq_sum_receipts I π b.val k.val k.isLt.le,
      receipts_before_binSecond I π b hb, Finset.sum_singleton]
  refine ⟨?_, ?_⟩
  · rw [load_eq_get _ c₁]
    exact (target_eq_none_iff _ _).mp ht c₁
  · rw [load_eq_get _ c₂]
    exact rejects_other_of_target_load_le_half I π k i c₂
      (fun he => hc.ne (Fin.ext (congrArg Fin.val he).symm)) htarget (hli.symm ▸ hx)

/-- The paper's actual optional labels and the selected optimal assignment.
The two directions of each designation are recorded, so `none` cannot hide
an eligible label. -/
structure ClassSelection (I : Instance) (π : Order I) where
  assignment : Label I → Fin (opt I)
  feasible : ∀ m, rowLoad I assignment m ≤ 1
  d0 : Option (Label I)
  f1 : Option (Label I)
  d0_of_small : ∀ b j, SmallSingleton I π b j → d0 = some (π j)
  small_of_d0 : ∀ a, d0 = some a → ∃ b j, SmallSingleton I π b j ∧ π j = a
  f1_huge : ∀ a, f1 = some a → 1 / 2 < I.size a
  f1_of_row : ∀ a b, d0 = some a → 1 / 2 < I.size b → assignment a = assignment b → f1 = some b
  row_of_f1 : ∀ b, f1 = some b → ∃ a, d0 = some a ∧ assignment a = assignment b

private theorem exists_selected_d0 (I : Instance) (π : Order I) :
    ∃ d0 : Option (Label I), (∀ b j, SmallSingleton I π b j → d0 = some (π j)) ∧
      (∀ a, d0 = some a → ∃ b j, SmallSingleton I π b j ∧ π j = a) := by
  classical
  by_cases h : ∃ b j, SmallSingleton I π b j
  · obtain ⟨b, j, hb⟩ := h
    refine ⟨some (π j), ?_, fun a ha => ⟨b, j, hb, Option.some.inj ha⟩⟩
    intro c k hc
    have hbc := smallSingleton_unique I π hb hc
    subst c
    have hjk : j = k := Finset.singleton_inj.mp (hb.1.symm.trans hc.1)
    rw [hjk]
  · exact ⟨none, fun b j hb => (h ⟨b, j, hb⟩).elim, by simp⟩

/-- Choose `d₀` from the trace and `f₁` in its row of the supplied optimum. -/
noncomputable def selectClasses (I : Instance) (π : Order I) (p : Label I → Fin (opt I))
    (hp : ∀ m, rowLoad I p m ≤ 1) : ClassSelection I π := by
  let d0 := (exists_selected_d0 I π).choose
  let hf := exists_designated_f1 I p hp d0
  exact ⟨p, hp, d0, hf.choose, (exists_selected_d0 I π).choose_spec.1,
    (exists_selected_d0 I π).choose_spec.2, hf.choose_spec.1, hf.choose_spec.2.1,
    hf.choose_spec.2.2⟩

@[simp] theorem selectClasses_assignment (I : Instance) (π : Order I) (p : Label I → Fin (opt I))
    (hp : ∀ m, rowLoad I p m ≤ 1) : (selectClasses I π p hp).assignment = p := rfl

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- The special bin `F` exists exactly when `f₁` opens its BF bin. -/
noncomputable def specialBin : Option (Fin (bins I π)) :=
  s.f1.bind fun a =>
    let b := finalDest I π (π.symm a)
    if π (binOpener I π b) = a then some b else none

@[simp] theorem specialBin_eq_some_iff (b : Fin (bins I π)) :
    s.specialBin = some b ↔ s.f1 = some (π (binOpener I π b)) := by
  unfold specialBin
  cases h : s.f1 with
  | none => simp
  | some a =>
    simp only [Option.bind_some, Option.some.injEq]
    split
    · rename_i hmatch
      constructor
      · intro he
        rw [← Option.some.inj he]
        exact hmatch.symm
      · intro h'
        rw [h', π.symm_apply_apply, finalDest_binOpener]
    · rename_i hmatch
      constructor
      · simp
      · intro h'
        exact (hmatch (by rw [h', π.symm_apply_apply, finalDest_binOpener])).elim

theorem d0_small (a : Label I) (ha : s.d0 = some a) : I.size a ≤ 1 / 2 := by
  obtain ⟨b, j, hj, rfl⟩ := s.small_of_d0 a ha
  exact hj.2

theorem small_of_f1 (a : Label I) (ha : s.f1 = some a) :
    ∃ b j, SmallSingleton I π b j ∧ s.assignment (π j) = s.assignment a := by
  obtain ⟨d, hd, he⟩ := s.row_of_f1 a ha
  obtain ⟨b, j, hj, rfl⟩ := s.small_of_d0 d hd
  exact ⟨b, j, hj, he⟩

theorem special_not_singleton (b : Fin (bins I π)) (hb : s.specialBin = some b) :
    (receipts I π b.val I.n).card ≠ 1 := by
  let j := binOpener I π b
  have hf : s.f1 = some (π j) := (s.specialBin_eq_some_iff b).mp hb
  obtain ⟨b₀, k, hk, hrow⟩ := s.small_of_f1 _ hf
  intro hc
  apply f1_not_singleton I π s.assignment s.feasible b₀ b k j hk (s.f1_huge _ hf) hrow
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hmem : j ∈ ({i} : Finset (Fin I.n)) := hi ▸ binOpener_mem I π b
  exact hi.trans (congrArg (fun a => ({a} : Finset (Fin I.n))) (Finset.mem_singleton.mp hmem).symm)

end ClassSelection

/-- The order of the tests implements the four disjoint paper classes. -/
inductive PaperBinClass where
  | dedicated | hugeFirst | big | common
  deriving DecidableEq

namespace ClassSelection

variable {I : Instance} {π : Order I} (s : ClassSelection I π)

/-- Dedicated bins take precedence over huge-first bins, which take
precedence over the size threshold for a big bin. -/
noncomputable def binClass (b : Fin (bins I π)) : PaperBinClass := by
  classical
  exact if (receipts I π b.val I.n).card = 1 then .dedicated else
    if 1 / 2 < I.size (π (binOpener I π b)) ∧ s.specialBin ≠ some b then .hugeFirst else
    if 5 / 6 ≤ bfLoad I π b then .big else .common

noncomputable def classBins (c : PaperBinClass) : Finset (Fin (bins I π)) :=
  Finset.univ.filter fun b => s.binClass b = c

noncomputable abbrev dedicatedBins := s.classBins .dedicated
noncomputable abbrev hugeFirstBins := s.classBins .hugeFirst
noncomputable abbrev bigBins := s.classBins .big
noncomputable abbrev commonBins := s.classBins .common
noncomputable def hBins : Finset (Fin (bins I π)) := s.dedicatedBins ∪ s.hugeFirstBins

@[simp] theorem mem_classBins (b : Fin (bins I π)) (c : PaperBinClass) :
    b ∈ s.classBins c ↔ s.binClass b = c := by simp [classBins]

@[simp] theorem mem_dedicatedBins (b : Fin (bins I π)) :
    b ∈ s.dedicatedBins ↔ (receipts I π b.val I.n).card = 1 := by
  rw [mem_classBins]
  unfold binClass
  split_ifs <;> simp_all

@[simp] theorem mem_hugeFirstBins (b : Fin (bins I π)) :
    b ∈ s.hugeFirstBins ↔ (receipts I π b.val I.n).card ≠ 1 ∧
      1 / 2 < I.size (π (binOpener I π b)) ∧ s.specialBin ≠ some b := by
  rw [mem_classBins]
  unfold binClass
  split_ifs <;> simp_all

@[simp] theorem mem_bigBins (b : Fin (bins I π)) :
    b ∈ s.bigBins ↔ (receipts I π b.val I.n).card ≠ 1 ∧
      (I.size (π (binOpener I π b)) ≤ 1 / 2 ∨ s.specialBin = some b) ∧
      5 / 6 ≤ bfLoad I π b := by
  rw [mem_classBins]
  unfold binClass
  split_ifs <;> simp_all
  by_cases hg : 2⁻¹ < I.size (π (binOpener I π b))
  · exact Or.inr (by solve_by_elim)
  · exact Or.inl (le_of_not_gt hg)

@[simp] theorem mem_commonBins (b : Fin (bins I π)) :
    b ∈ s.commonBins ↔ (receipts I π b.val I.n).card ≠ 1 ∧
      (I.size (π (binOpener I π b)) ≤ 1 / 2 ∨ s.specialBin = some b) ∧
      bfLoad I π b < 5 / 6 := by
  rw [mem_classBins]
  unfold binClass
  split_ifs <;> simp_all
  by_cases hg : 2⁻¹ < I.size (π (binOpener I π b))
  · exact Or.inr (by solve_by_elim)
  · exact Or.inl (le_of_not_gt hg)

/-- Any two different classes are disjoint. -/
theorem classBins_disjoint {c d : PaperBinClass} (h : c ≠ d) :
    Disjoint (s.classBins c) (s.classBins d) := by
  apply Finset.disjoint_left.mpr
  intro b hc hd
  exact h ((s.mem_classBins b c).mp hc |>.symm.trans ((s.mem_classBins b d).mp hd))

/-- The union of the four classes contains exactly the actual bins. -/
theorem classBins_union : s.hBins ∪ s.bigBins ∪ s.commonBins = Finset.univ := by
  ext b
  rw [Finset.mem_union, Finset.mem_union, hBins, Finset.mem_union,
    mem_classBins, mem_classBins, mem_classBins, mem_classBins]
  cases s.binClass b <;> simp

/-- `F`, when defined, is either big or common (never dedicated or huge-first). -/
theorem special_big_or_common {b : Fin (bins I π)} (hb : s.specialBin = some b) :
    b ∈ s.bigBins ∨ b ∈ s.commonBins := by
  by_cases hl : 5 / 6 ≤ bfLoad I π b
  · exact Or.inl ((s.mem_bigBins b).mpr ⟨s.special_not_singleton b hb, Or.inr hb, hl⟩)
  · exact Or.inr ((s.mem_commonBins b).mpr ⟨s.special_not_singleton b hb, Or.inr hb, lt_of_not_ge hl⟩)

/-- Big and common bins other than `F` have non-huge openers and genuine
opening pairs. The special-bin exclusion is essential here. -/
theorem big_or_common_opening_pair {b : Fin (bins I π)}
    (hb : b ∈ s.bigBins ∨ b ∈ s.commonBins) (hF : s.specialBin ≠ some b) :
    (receipts I π b.val I.n).card ≠ 1 ∧ I.size (π (binOpener I π b)) ≤ 1 / 2 := by
  have h : (receipts I π b.val I.n).card ≠ 1 ∧
      (I.size (π (binOpener I π b)) ≤ 1 / 2 ∨ s.specialBin = some b) :=
    hb.elim (fun hi => ⟨((s.mem_bigBins b).mp hi).1, ((s.mem_bigBins b).mp hi).2.1⟩)
      (fun hi => ⟨((s.mem_commonBins b).mp hi).1, ((s.mem_commonBins b).mp hi).2.1⟩)
  exact ⟨h.1, h.2.resolve_right hF⟩

end ClassSelection
end BFAbsolute.DosaSgall
