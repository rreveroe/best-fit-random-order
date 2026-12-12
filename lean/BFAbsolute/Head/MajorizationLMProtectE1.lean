import BFAbsolute.Head.MajorizationLMProtect
import BFAbsolute.Head.FullCore
import BFAbsolute.Head.FullCutWaiting
import BFAbsolute.Head.ShortCut

namespace BFAbsolute.Head

open BFShared BFAbsolute.Cut

noncomputable section

/-- The physical one-old, low-peak residue before replacing the core order by
its projected ranking. The first charged item is the old bin's only core. -/
structure ThirdE1Residue (I : Instance) (π : Order I) (first : Fin I.n) : Prop where
  sixRows : opt I = 6
  fullPrice : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ)
  top : (bins I π : ℝ) = totalPrice I (1 / 3) + 1
  oneOld : oldCount I π (1 / 3) = 1
  firstCore : 1 / 3 < I.size (π first)
  firstMedium : I.size (π first) ≤ 1 / 2
  firstOld : destAt I π first = 0
  firstMin : ∀ i : Fin I.n, i < first → I.size (π i) ≤ 1 / 3
  uniqueOldCore : ∀ i : Fin I.n, destAt I π i = 0 → 1 / 3 < I.size (π i) → i = first

/-- The low-peak side of the one-old six-box branch yields the actual residue. -/
theorem full_third_six_one_old_E1_residue (I : Instance) (π : Order I)
    (hk : opt I = 6) (hfull : totalPrice I (1 / 3) = 9) (hB : bins I π = 10)
    (hold : oldCount I π (1 / 3) = 1) (hlo : maxPrefix I π (1 / 3) (4 / 3) ≤ 1 / 3) :
    ∃ first, ThirdE1Residue I π first := by
  obtain ⟨first, hcore, hmin⟩ := exists_first_core I π (1 / 3) (by rw [hfull]; norm_num)
  have hfull' : totalPrice I (1 / 3) = (3 / 2 : ℝ) * (opt I : ℝ) := by rw [hfull, hk]; norm_num
  have htop : (bins I π : ℝ) = totalPrice I (1 / 3) + 1 := by rw [hfull, hB]; norm_num
  obtain ⟨hrec, hmed, huniq⟩ := full_third_one_old_residue I π hfull' htop.ge hold
    first hcore hmin (4 / 3) (by norm_num) (hlo.trans (by norm_num))
  exact ⟨first, hk, hfull', htop, hold, hcore, hmed, hrec, hmin, huniq⟩

/-- Start after both the cut and the first core, regardless of which occurs first. -/
def thirdE1Start {I : Instance} (π : Order I) (first : Fin I.n) : ℕ :=
  max (cutTime I π (1 / 3)) (first.val + 1)

variable {I : Instance} {π : Order I} {first : Fin I.n}

theorem ThirdE1Residue.core_after (h : ThirdE1Residue I π first) (i : Fin I.n)
    (hne : i ≠ first) (hi : 1 / 3 < I.size (π i)) : thirdE1Start π first ≤ i.val := by
  obtain ⟨hcut, _⟩ := one_old_suffix_saturated I π h.top h.oneOld first h.firstCore
    h.firstMedium h.firstOld h.uniqueOldCore
  have hlt : first < i := lt_of_le_of_ne (le_of_not_gt (fun hbefore =>
    (not_le_of_gt hi) (h.firstMin i hbefore))) hne.symm
  exact max_le (hcut i hne hi).1 (Nat.succ_le_of_lt hlt)

/-- Use the same actual waiting-slot dynamics as E2, but only on the E1
suffix. Its initial time excludes the unique old core. -/
theorem ThirdE1Residue.suffix_ready (h : ThirdE1Residue I π first) :
    ThirdSuffixReady I π (thirdE1Start π first) := by
  obtain ⟨hcore, b, _, _, _, _, _, hbu, hrest⟩ := one_old_suffix_saturated I π h.top h.oneOld
    first h.firstCore h.firstMedium h.firstOld h.uniqueOldCore
  have hu c (hc : c ∈ newIndices I π (1 / 3)) : binUnits I π (1 / 3) c I.n ≤ 2 := by
    by_cases he : c = b
    · rw [he, hbu]; omega
    · exact (hrest c hc he).le
  have hn (i : Fin I.n) (hi : thirdE1Start π first ≤ i.val) (hc : 1 / 3 < I.size (π i)) :
      oldCount I π (1 / 3) ≤ destAt I π i := by
    have ht : first.val + 1 ≤ i.val := (le_max_right _ _).trans hi
    exact (hcore i (fun he => by rw [he] at ht; omega) hc).2
  exact ⟨le_max_left _ _, hn, hu, fun i hi hl =>
    saturated_new_large_opens I π hu i hl (hn i hi (by linarith only [hl]))⟩

/-- The initialized E1 suffix has no waiting medium. Its only possible prior
core at or after the cut is the single old medium. -/
theorem ThirdE1Residue.waiting_empty (h : ThirdE1Residue I π first) :
    ¬ ∃ w, ThirdWaitingAt I π (thirdE1Start π first) w := by
  apply third_waiting_empty_of_no_prior_new_core
  intro i _ hi hcore
  by_cases he : i = first
  · rw [he, h.firstOld, h.oneOld]
    omega
  · exact (not_lt_of_ge (h.core_after i he hcore) hi).elim

private theorem lmE1_code_large (A : FullThirdMatching I) (l : Label I) (hl : 1 / 2 < I.size l) :
    A.code l = opt I + (A.large.symm ⟨l, hl⟩).val := by
  let j := A.large.symm ⟨l, hl⟩
  have hc : 1 / 3 < I.size l := by linarith only [hl]
  have hj : A.coreEquiv (Sum.inr j) = ⟨l, hc⟩ := by
    apply Subtype.ext
    change (A.large j).val = l
    exact congrArg Subtype.val (A.large.apply_symm_apply ⟨l, hl⟩)
  have hh : A.coreEquiv.symm ⟨l, hc⟩ = Sum.inr j := by rw [← hj, Equiv.symm_apply_apply]
  rw [FullThirdMatching.code, dif_pos hc, hh]

/-- The ranked codes of large labels decrease weakly with their physical
sizes, including ties. -/
theorem FullThirdMatching.large_size_ge_of_code_le (A : FullThirdMatching I) (l k : Label I)
    (hl : 1 / 2 < I.size l) (hk : 1 / 2 < I.size k) (hcode : A.code l ≤ A.code k) :
    I.size k ≤ I.size l := by
  rw [lmE1_code_large A l hl, lmE1_code_large A k hk] at hcode
  have hle : A.large.symm ⟨l, hl⟩ ≤ A.large.symm ⟨k, hk⟩ := by
    change (A.large.symm ⟨l, hl⟩).val ≤ (A.large.symm ⟨k, hk⟩).val
    omega
  simpa only [Equiv.apply_symm_apply] using A.antitone_large hle

private theorem lmE1_large_core_after (h : ThirdE1Residue I π first) (l : Fin I.n)
    (hl : 1 / 2 < I.size (π l)) : thirdE1Start π first ≤ l.val := by
  refine h.core_after l (fun he => ?_) (by linarith only [hl])
  rw [he] at hl
  exact (not_lt_of_ge h.firstMedium) hl

/-- The ranked waiting test in the actual E1 suffix: a waiting medium cannot
be guaranteed compatible with a large that actually opens. -/
theorem ThirdE1Residue.waiting_code_gt (h : ThirdE1Residue I π first) (A : FullThirdMatching I)
    {l w : Fin I.n} (hl : 1 / 2 < I.size (π l)) (hw : ThirdWaitingAt I π l.val w) :
    A.code (π l) - opt I < A.code (π w) := by
  apply lt_of_not_ge
  intro hc
  have hop := h.suffix_ready.large_opens l (lmE1_large_core_after h l hl) hl
  exact (not_le_of_gt (third_waiting_rejected_of_opens hw hop))
    (A.code_fit (π w) (π l) hw.2.2.1.1 hw.2.2.1.2 hl hc)

/-- In the actual E1 residue a medium after a protected large cannot pass the
rank compatibility test with that large. The three witnesses before large
`0` have lower (or equal) codes and are distinct physical arrivals. -/
theorem ThirdE1Residue.medium_after_protected_code_gt (h : ThirdE1Residue I π first)
    (A : FullThirdMatching I) (large : Fin 4 → Fin I.n) (hinj : Function.Injective large)
    (hlarge : ∀ a, 1 / 2 < I.size (π (large a))) (hprev : ∀ a ≠ 0, large a < large 0)
    (hrank : ∀ a ≠ 0, A.code (π (large a)) ≤ A.code (π (large 0)))
    (m : Fin I.n) (hafter : large 0 < m)
    (hm : 1 / 3 < I.size (π m)) (hmed : I.size (π m) ≤ 1 / 2) :
    A.code (π (large 0)) - opt I < A.code (π m) := by
  let R := h.suffix_ready
  let b (a : Fin 4) := destAt I π (large a)
  have ha (a : Fin 4) : thirdE1Start π first ≤ (large a).val := lmE1_large_core_after h _ (hlarge a)
  have hma : thirdE1Start π first ≤ m.val := (ha 0).trans hafter.le
  have hb (a : Fin 4) : b a ∈ newIndices I π (1 / 3) := Finset.mem_Ico.mpr
    ⟨R.core_new _ (ha a) (by linarith only [hlarge a]),
      (destAt_lt I π (large a)).trans_le (length_mono_between I π
        (Nat.succ_le_of_lt (large a).isLt) le_rfl)⟩
  have hno (a : Fin 4) (u : Fin I.n) (he : destAt I π u = b a) (hne : u ≠ large a) :
      I.size (π u) ≤ 1 / 3 := by
    by_contra! hc
    exact third_no_large_and_other_core I π (b a) (R.new_units_le _ (hb a)) (large a) u
      (mem_receipts.mpr ⟨(large a).isLt, rfl⟩) (mem_receipts.mpr ⟨u.isLt, he.symm⟩)
      hne.symm (hlarge a) hc
  have hbinj : Function.Injective b := by
    intro a c he
    by_contra hne
    have hsmall := hno a (large c) he.symm (fun h' => hne (hinj h').symm)
    linarith only [hsmall, hlarge c]
  have hsize (a : Fin 4) : I.size (π (large 0)) ≤ I.size (π (large a)) := by
    by_cases he : a = 0
    · rw [he]
    · exact A.large_size_ge_of_code_le _ _ (hlarge a) (hlarge 0) (hrank a he)
  obtain ⟨a, _, hclean⟩ := full_third_six_same_size_protected I π h.sixRows h.fullPrice large hlarge
    hbinj hprev hsize (R.large_opens _ (ha 0) (hlarge 0)) hno m.val (Nat.succ_le_of_lt hafter) m.isLt.le
  apply lt_of_not_ge
  intro hcode
  have hfit := A.code_fit (π m) (π (large 0)) hm hmed (hlarge 0) hcode
  let s := stateAfter I π m.val
  have hal : large a < m := by
    by_cases he : a = 0
    · rwa [he]
    · exact (hprev a he).trans hafter
  let i : Fin s.length := ⟨b a, (destAt_lt I π (large a)).trans_le
    (length_mono_between I π (Nat.succ_le_of_lt hal) m.isLt.le)⟩
  have hci : s.get i = I.size (π (large 0)) := by rw [← load_eq_get]; exact hclean
  have hifit : s.get i + I.size (π m) ≤ 1 := by rw [hci, add_comm]; exact hfit
  have htarget : target s (I.size (π m)) ≠ none := fun ht =>
    (not_le_of_gt ((target_eq_none_iff _ _).mp ht i)) hifit
  have hpre : preLoad I π m ≠ 0 := fun hz => htarget (target_none_of_preLoad_zero I π m hz)
  obtain ⟨w, hw, hd⟩ := third_medium_joins_waiting R m hma hm hpre
  have hload : preLoad I π m = I.size (π w) := by
    rw [preLoad, ← hd, load_eq_sum_receipts I π _ _ m.isLt.le, hw.2.2.2, Finset.sum_singleton]
  cases ht : target s (I.size (π m)) with
  | none => exact htarget ht
  | some c =>
    have hc : destAt I π m = c.val := by
      change ((target s (I.size (π m))).map Fin.val).getD s.length = c.val
      simp only [ht, Option.map_some, Option.getD_some]
    have hc' : s.get c = preLoad I π m := by rw [← load_eq_get, preLoad, hc]
    have hmax := ((target_eq_some_iff s (I.size (π m)) c).mp ht).2.1 i hifit
    rw [hci, hc', hload] at hmax
    exact (not_le_of_gt (hlarge 0)) (hmax.trans hw.2.2.1.2)

end

end BFAbsolute.Head
