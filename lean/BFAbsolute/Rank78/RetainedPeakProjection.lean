import BFAbsolute.Rank78.AugmentedClock
import BFAbsolute.Rank78.Gate
import BFAbsolute.Prefix.AugmentedOrder
import Mathlib.Data.Fintype.EquivFin

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Prefix BFAbsolute.Cut
open scoped BigOperators

noncomputable section

/-- Number the actual augmented labels with physical labels first, exactly
as required by the uniform real-order projection. -/
def retainedAugIndex {I : Instance} (f : Label I → Fin (opt I)) :
    Fin (I.n + 5 * opt I) ≃ AugLabel f :=
  let ev : VirtualLabel I ≃ Fin (5 * opt I) := Fintype.equivFinOfCardEq (by
    simp [VirtualLabel, Fintype.card_prod, Fintype.card_option, Nat.mul_comm])
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Label I)) ev.symm)).trans
    (physicalVirtualEquiv f)

@[simp] theorem retainedAugIndex_realIn {I : Instance} (f : Label I → Fin (opt I)) (a : Label I) :
    retainedAugIndex f (realIn (5 * opt I) a) = realLift f a := by
  rw [show realIn (5 * opt I) a = Fin.castAdd (5 * opt I) a from Fin.ext rfl]
  unfold retainedAugIndex
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd] <;> rfl

private theorem take_filterMap_lift {α β : Type*} (f : α → Option β) (l : List α) (t : ℕ)
    (ht : t ≤ (l.filterMap f).length) : ∃ u ≤ l.length, (l.take u).filterMap f = (l.filterMap f).take t := by
  induction l generalizing t with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons a l ih =>
    cases t with
    | zero => exact ⟨0, Nat.zero_le _, by simp⟩
    | succ t =>
      cases h : f a with
      | none =>
        rw [List.filterMap_cons_none h] at ht
        obtain ⟨u, hu, he⟩ := ih (t + 1) ht
        exact ⟨u + 1, Nat.succ_le_succ hu, by simp [h, he]⟩
      | some b =>
        rw [List.filterMap_cons_some h] at ht
        obtain ⟨u, hu, he⟩ := ih t (by simpa using ht)
        exact ⟨u + 1, Nat.succ_le_succ hu, by simp [h, he]⟩

private theorem mem_take_ofFn_equiv_iff {n t : ℕ} {A : Type*} (e : Fin n ≃ A)
    (ht : t ≤ n) (a : A) : a ∈ (List.ofFn fun j => e j).take t ↔ (e.symm a).val < t := by
  have hlist : (List.ofFn fun j => e j).take t = List.ofFn (fun j : Fin t => e (j.castLE ht)) := by
    apply List.ext_getElem (by simp [Nat.min_eq_left ht])
    intro i hi hi'
    simp [List.getElem_ofFn]
  rw [hlist, List.mem_ofFn]
  constructor
  · rintro ⟨j, hj⟩
    rw [← hj, e.symm_apply_apply]
    exact j.isLt
  · intro ha
    exact ⟨⟨(e.symm a).val, ha⟩, e.apply_symm_apply a⟩

/-- A sum over selected labels equals the sum over the corresponding initial positions. -/
theorem sum_prefix_selector {n t : ℕ} {A : Type*} [Fintype A] (e : Fin n ≃ A)
    (ht : t ≤ n) (w : A → ℝ) :
    (∑ a, if (e.symm a).val < t then w a else 0) = ∑ j : Fin t, w (e (j.castLE ht)) := by
  calc
    _ = ∑ j : Fin n, (if j.val < t then w (e j) else 0) := by
      simpa only [e.symm_apply_apply] using
        (Equiv.sum_comp e (fun a => if (e.symm a).val < t then w a else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun j _ => j.castLE ht)
      · intro j _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      · intro i _ j _ he
        exact Fin.ext (congrArg (fun k : Fin n => k.val) he)
      · intro j hj
        exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _
        rfl

/-- Every physical prefix is the projection of a genuine prefix of the
augmented permutation. The witness works for all functions on its labels. -/
theorem projected_prefix_selector {I : Instance} (f : Label I → Fin (opt I))
    (σ : Equiv.Perm (Fin (I.n+5*opt I))) {t : ℕ} (ht : t ≤ I.n) :
    ∃ u ≤ I.n+5*opt I, ∀ a : Label I,
      (((σ.trans (retainedAugIndex f)).symm (realLift f a)).val < u ↔ ((realOrder σ).symm a).val < t) := by
  let L := List.ofFn (fun j => σ j)
  have hlen : t ≤ (L.filterMap (realLabel (n := I.n))).length := by
    change t ≤ (realWord σ).length
    simpa using ht
  obtain ⟨u,hu,hTake⟩ := take_filterMap_lift realLabel L t hlen
  have hu' : u ≤ I.n+5*opt I := by simpa [L] using hu
  refine ⟨u,hu',fun a => ?_⟩
  have hinv : (retainedAugIndex f).symm (realLift f a) = realIn (5 * opt I) a := by
    rw [← retainedAugIndex_realIn f a, Equiv.symm_apply_apply]
  change (σ.symm ((retainedAugIndex f).symm (realLift f a))).val < u ↔ _
  rw [hinv, ← mem_take_ofFn_equiv_iff σ hu', ← mem_take_ofFn_equiv_iff (realOrder σ) ht,
    ofFn_realOrder σ]
  change realIn (5 * opt I) a ∈ L.take u ↔ a ∈ (L.filterMap realLabel).take t
  rw [← hTake, List.mem_filterMap]
  constructor
  · intro ha
    exact ⟨realIn (5 * opt I) a, ha, realLabel_realIn a⟩
  · rintro ⟨i, hi, he⟩
    have hi' : i = realIn (5 * opt I) a := (realLabel_eq_some_iff i a).mp he
    simpa only [hi'] using hi

private theorem prefixScore_eq_fin_sum (I : Instance) (π : Order I) {t : ℕ} (ht : t ≤ I.n) :
    prefixScore I π t = ∑ j : Fin t, extraRaw I (fun _ => 0) (π (j.castLE ht)) := by
  unfold prefixScore positions
  rw [Finset.sum_filter]
  simpa only [Equiv.refl_symm, Equiv.refl_apply, extraRaw, add_zero] using
    (sum_prefix_selector (Equiv.refl (Fin I.n)) ht (fun j => extraRaw I (fun _ => 0) (π j)))

/-- Each original-price prefix is covered by a prefix of the actual uncharged
retained vector. Only the physical labels enter the projected original order. -/
theorem earlyPeak_projected_le_uncharged_retained {I : Instance} (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) (retain : Fin (opt I) → ℕ)
    (hr : ∀ j, retain j ≤ rowMissing f j) (σ : Equiv.Perm (Fin (I.n + 5 * opt I))) :
    earlyPeak I (realOrder σ) - 3 * D I + 3 * (∑ j, (retain j : ℝ)) ≤
      peak (wordStep (fun j => augWeights I f (fun _ => 0) retain (retainedAugIndex f (σ j))))
        (I.n + 5 * opt I) := by
  classical
  let w := augWeights I f (fun _ => 0) retain
  let p := σ.trans (retainedAugIndex f)
  let P := peak (wordStep (fun j => w (p j))) (I.n + 5 * opt I)
  change earlyPeak I (realOrder σ) - 3 * D I + 3 * (∑ j, (retain j : ℝ)) ≤ P
  have hpeak : earlyPeak I (realOrder σ) ≤ P + 3 * D I - 3 * (∑ j, (retain j : ℝ)) := by
    unfold earlyPeak
    apply Finset.sup'_le
    intro t ht
    have ht' : t ≤ I.n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    obtain ⟨u,hu',hselect⟩ := projected_prefix_selector f σ ht'
    let sel (a : AugLabel f) := decide ((p.symm a).val < u)
    have hsel (a : Label I) : (sel (realLift f a) = true) ↔ ((realOrder σ).symm a).val < t := by
      simpa only [sel, decide_eq_true_eq, p] using hselect a
    have hreal : (∑ a : Label I, if sel (realLift f a) then extraRaw I (fun _ => 0) a else 0) =
        prefixScore I (realOrder σ) t := by
      rw [prefixScore_eq_fin_sum I (realOrder σ) ht']
      simp only [hsel]
      exact sum_prefix_selector (realOrder σ) ht' (extraRaw I (fun _ => 0))
    have haug : (∑ a, if sel a then w a else 0) = height (wordStep (fun j => w (p j))) u := by
      rw [height_wordStep_eq_sum_cast _ hu']
      simpa only [sel, decide_eq_true_eq] using sum_prefix_selector p hu' w
    have hcover := augWeights_prefix I f hf (fun _ => 0) retain hr sel
    change (∑ a : Label I, if sel (realLift f a) then extraRaw I (fun _ => 0) a else 0) - 3 * D I ≤
      (∑ a, if sel a then w a else 0) - 3 * (∑ j, (retain j : ℝ)) at hcover
    rw [hreal, haug] at hcover
    have hpref : height (wordStep (fun j => w (p j))) u ≤ P := height_le_peak _ hu'
    linarith only [hcover, hpref]
  linarith only [hpeak]

/-- Uniform projection gives the physical mean, with the exact deterministic
retained-price shift. There is no BF execution on virtual labels. -/
theorem permMean_earlyPeak_sub_deficit_add_retain_le_augmented_peak {I : Instance}
    (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1) (retain : Fin (opt I) → ℕ)
    (hr : ∀ j, retain j ≤ rowMissing f j) :
    permMean I (earlyPeak I) - 3 * D I + 3 * (∑ j, (retain j : ℝ)) ≤
      𝔼 σ : Equiv.Perm (Fin (I.n + 5 * opt I)),
        peak (wordStep (fun j => augWeights I f (fun _ => 0) retain (retainedAugIndex f (σ j))))
          (I.n + 5 * opt I) := by
  rw [permMean_eq_expect, ← realOrder_uniform I.n (5 * opt I) (earlyPeak I)]
  calc
    _ = (𝔼 σ : Equiv.Perm (Fin (I.n + 5 * opt I)),
        (earlyPeak I (realOrder σ) - 3 * D I + 3 * (∑ j, (retain j : ℝ)))) := by
      simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const]
    _ ≤ _ := Finset.expect_le_expect (s := Finset.univ) fun σ _ =>
      earlyPeak_projected_le_uncharged_retained f hf retain hr σ

end

end BFAbsolute.Rank78
