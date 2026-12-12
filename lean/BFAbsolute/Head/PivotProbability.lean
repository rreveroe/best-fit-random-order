import BFAbsolute.Head.PivotPeak
import Mathlib.Data.Fintype.OfMap

namespace BFAbsolute.Head.Pivot

open scoped BigOperators

private theorem stepSum_perm {α : Type*} (x : α → ℝ) {u w : List α} (h : u.Perm w) :
    stepSum x u = stepSum x w := (h.map x).sum_eq

private theorem stepSum_flatten {α : Type*} (x : α → ℝ) (gs : List (List α)) :
    stepSum (stepSum x) gs = stepSum x gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih]

private theorem stepSum_neg {α : Type*} (x : α → ℝ) (w : List α) :
    stepSum (fun a => -x a) w = -stepSum x w := by
  induction w with
  | nil => simp
  | cons a w ih => simp only [stepSum_cons, ih]; abel

private theorem stepSum_split {α : Type*} (x : α → ℝ) (neg : α → Bool) (labels : List α) :
    stepSum x (labels.filter (fun a => !neg a)) + stepSum x (labels.filter neg) = stepSum x labels := by
  have h := stepSum_perm x (GapWord.assemble_perm_sections (GapWord.split neg labels))
  simpa only [GapWord.assemble_split, GapWord.flatten_gaps_split, GapWord.negativeOrder_split,
    stepSum_append] using h.symm

/-- Drop labels are numbered by the negative inventory; the extra, last label
is virtual. -/
noncomputable def dropWeight {α : Type*} (x : α → ℝ) (bs : List α) (d : ℝ) :
    Fin (bs.length + 1) → ℝ := Fin.lastCases d (fun j => -x (bs.get j))

private theorem ofFn_dropWeight {α : Type*} (x : α → ℝ) (bs : List α) (d : ℝ) :
    List.ofFn (dropWeight x bs d) = bs.map (fun b => -x b) ++ [d] := by
  rw [List.ofFn_succ_last, ← List.ofFn_get bs, List.map_ofFn]
  simp [dropWeight, Function.comp_def]

private theorem cycleDecline_labelled {α : Type*} (x : α → ℝ) (neg : α → Bool)
    (labels : List α) (d : ℝ)
    (g : IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a))) :
    cycleDecline (stepSum x ∘ g.val) (dropWeight x (labels.filter neg) d) = d - stepSum x labels := by
  unfold cycleDecline
  simp only [← List.sum_ofFn, ofFn_dropWeight, ← List.map_ofFn, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero]
  change stepSum (fun b => -x b) (labels.filter neg) + d - stepSum (stepSum x) (List.ofFn g.val) = _
  rw [stepSum_neg, stepSum_flatten, stepSum_perm x g.property]
  linarith only [stepSum_split x neg labels]

private theorem labelGapGain_nonnegative {α : Type*} (x : α → ℝ) (neg : α → Bool)
    (labels : List α) (hn : ∀ a, neg a = false → 0 ≤ x a)
    (g : IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a))) (i) :
    0 ≤ stepSum x (g.val i) := by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  have hmem : a ∈ (List.ofFn g.val).flatten :=
    List.mem_flatten.mpr ⟨g.val i, List.mem_ofFn.mpr ⟨i, rfl⟩, ha⟩
  have ht := (List.mem_filter.mp (g.property.mem_iff.mp hmem)).2
  exact hn a (by simpa using ht)

/-- For each marked-circle input, its concrete read-out word has the actual
prefix event exactly when that circle assignment is good. -/
theorem labelledCircle_prefixBound_iff_good {α : Type*} (x : α → ℝ) (neg : α → Bool)
    (labels : List α) (d : ℝ) (h : (labels.filter neg).Nodup)
    (hn : ∀ a, neg a = false → 0 ≤ x a) (hd : 0 ≤ d)
    (g : IndexedGaps ((labels.filter neg).length + 1) (labels.filter (fun a => !neg a)))
    (σ : Equiv.Perm (Fin ((labels.filter neg).length + 1))) :
    PrefixBound x d ((labelledCircleWordEquiv neg labels h (g, σ)).1.val) ↔
      CutGood (stepSum x ∘ g.val) (dropWeight x (labels.filter neg) d ∘ σ)
        (virtualSlot (Fin.last (labels.filter neg).length) σ) d := by
  let bs := labels.filter neg
  let last := Fin.last bs.length
  let c := virtualSlot last σ
  let ρ := cutRotate last c
  let τ : CutAssignment last last := ⟨ρ.trans σ, by
    change σ (ρ last) = last
    rw [show ρ last = c from cutRotate_at_mark last c]
    exact σ.apply_symm_apply last⟩
  let data := ((indexedGapsLinearEquiv neg labels)
    (reindexGaps (labels.filter (fun a => !neg a)) ρ g),
    permLinearOrderEquiv bs h (cutAssignmentLinearEquiv last last τ))
  let w := (GapWord.labelledGapProductEquiv neg labels).symm data
  let e := GapWord.split neg w.val
  have hdata : GapWord.labelledGapProductEquiv neg labels w = data := Equiv.apply_symm_apply _ _
  have hg : e.gaps = List.ofFn (g.val ∘ ρ) := congrArg (fun p => p.1.val) hdata
  have hb : e.negativeOrder = List.ofFn (fun i => bs.get (cutAssignmentLinearEquiv last last τ i)) :=
    congrArg (fun p => p.2.val) hdata
  have hassem : e.assemble = w.val := GapWord.assemble_split _ _
  change PrefixBound x d w.val ↔ CutGood (stepSum x ∘ g.val) (dropWeight x bs d ∘ σ) c d
  rw [← hassem]
  apply prefixBound_iff_cutGood e x (stepSum x ∘ g.val) (dropWeight x bs d ∘ σ) c d
      (GapWord.valid_split _ _) hn hd
  · rw [hg, List.map_ofFn]
    rfl
  · rw [hb, List.map_ofFn, List.ofFn_succ_last]
    congr 1
    · apply congrArg List.ofFn
      funext j
      have hj := cutAssignmentLinearEquiv_label last last τ j
      simp only [last, Fin.succAbove_last] at hj
      change dropWeight x bs d (σ (ρ (Fin.castSucc j))) =
        -x (bs.get (cutAssignmentLinearEquiv last last τ j))
      rw [← show Fin.castSucc (cutAssignmentLinearEquiv last last τ j) = σ (ρ (Fin.castSucc j)) from hj]
      simp [dropWeight]
    · change [dropWeight x bs d (σ (ρ last))] = [d]
      rw [show σ (ρ last) = last from τ.property]
      simp [dropWeight, last]

/-- If the adjusted word has no negative labels and nonpositive total weight,
every original labelled shuffle has all prefixes at most zero. -/
theorem prefixBound_shuffle_of_no_negative {α : Type*} (x : α → ℝ) (neg : α → Bool)
    (labels : List α) (hn : ∀ a, neg a = false → 0 ≤ x a)
    (hm : labels.filter neg = []) (ht : stepSum x labels ≤ 0)
    (σ : Equiv.Perm (Fin labels.length)) :
    PrefixBound x 0 (List.ofFn (fun i => labels.get (σ i))) := by
  have hp : (List.ofFn (fun i => labels.get (σ i))).Perm labels :=
    (Equiv.Perm.ofFn_comp_perm σ labels.get).trans (by rw [List.ofFn_get])
  refine prefixBound_of_nonnegative_of_sum_nonpos x _ (fun a ha => hn a ?_) (stepSum_perm x hp ▸ ht)
  cases h : neg a
  · rfl
  · have hmem := List.mem_filter.mpr ⟨hp.mem_iff.mp ha, h⟩
    rw [hm] at hmem
    exact False.elim (List.not_mem_nil hmem)

/-- The indicator of the true prefix event in a shuffle of the labelled list. -/
noncomputable def prefixGoodScore {α : Type*} (x : α → ℝ) (d : ℝ) (labels : List α)
    (σ : Equiv.Perm (Fin labels.length)) : ℝ := by
  classical
  exact if PrefixBound x d (List.ofFn (fun i => labels.get (σ i))) then 1 else 0

/-- Positive-negative-count branch of the labelled pivot probability bound.
A nonpositive total, nonnegative gaps, and drops at most `d` suffice. -/
theorem pivot_good {α : Type*} (x : α → ℝ) (neg : α → Bool) (labels : List α) (d : ℝ)
    (h : labels.Nodup) (hd : 0 ≤ d) (hn : ∀ a, neg a = false → 0 ≤ x a)
    (hm : 0 < (labels.filter neg).length) (hb : ∀ a ∈ labels.filter neg, -x a ≤ d)
    (ht : stepSum x labels ≤ 0) :
    (2 : ℝ) / ((labels.filter neg).length + 1 : ℕ) ≤
      (∑ σ, prefixGoodScore x d labels σ) / Fintype.card (Equiv.Perm (Fin labels.length)) := by
  classical
  let n := (labels.filter neg).length + 1
  let G := IndexedGaps n (labels.filter (fun a => !neg a))
  let A := Equiv.Perm (Fin n)
  let E := labelledCircleShuffleEquiv neg labels h
  let last : Fin n := Fin.last (labels.filter neg).length
  let weight := dropWeight x (labels.filter neg) d
  let f := prefixGoodScore x d labels
  letI : Fintype G := Fintype.ofInjective (fun g : G => E (g, Equiv.refl _))
    (fun _ _ he => congrArg Prod.fst (E.injective he))
  letI : Nonempty G := ⟨(E.symm (Equiv.refl _, last)).1⟩
  have hE (g : G) (σ : A) : f (E (g, σ)).1 =
      if CutGood (stepSum x ∘ g.val) (weight ∘ σ) (virtualSlot last σ) d then 1 else 0 := by
    unfold f prefixGoodScore
    rw [← permLinearOrderEquiv_apply labels h]
    change (if PrefixBound x d
        ((permLinearOrderEquiv labels h) ((permLinearOrderEquiv labels h).symm
          (labelledCircleWordEquiv neg labels (h.filter _) (g, σ)).1)).val then 1 else 0) = _
    rw [Equiv.apply_symm_apply, labelledCircle_prefixBound_iff_good x neg labels d (h.filter _) hn hd]
  have hsum (g : G) : (∑ σ : A, f (E (g, σ)).1) =
      (goodAssignments (stepSum x ∘ g.val) weight last).card := by
    simp_rw [hE]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hv : weight last = d := by simp [weight, dropWeight, last]
    apply congrArg (fun s : Finset A => (s.card : ℝ))
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [hv] using (mem_goodAssignments (stepSum x ∘ g.val) weight last σ).symm
  have hcA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hweight (j : Fin n) : weight j ≤ d := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [weight, dropWeight]
    · simpa [weight, dropWeight] using hb _ (List.get_mem (labels.filter neg) k)
  have hrow (g : G) : (2 : ℝ) / n * Fintype.card A ≤ ∑ σ : A, f (E (g, σ)).1 := by
    rw [hsum]
    apply (le_div_iff₀ hcA).mp
    have hv : weight last = d := by simp [weight, dropWeight, last]
    have hg (j : Fin n) : 0 ≤ (stepSum x ∘ g.val) j := labelGapGain_nonnegative x neg labels hn g j
    have hD : d ≤ cycleDecline (stepSum x ∘ g.val) weight := by
      rw [cycleDecline_labelled x neg labels d g]
      linarith only [ht]
    simpa only [hv] using goodAssignments_density (stepSum x ∘ g.val) weight last
      (show 2 ≤ n by dsimp [n]; omega) (hv.symm ▸ hd) hg (fun j => hv.symm ▸ hweight j) (hv.symm ▸ hD)
  change (2 : ℝ) / n ≤ (∑ σ, f σ) / _
  rw [← labelledCircleShuffle_uniform_mean neg labels h f]
  change (2 : ℝ) / n ≤ (∑ p : G × A, f (E p).1) / Fintype.card (G × A)
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  apply (le_div_iff₀ (mul_pos hcG hcA)).mpr
  calc
    (2 : ℝ) / n * (Fintype.card G * Fintype.card A) = ∑ _ : G, (2 : ℝ) / n * Fintype.card A := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ac_rfl
    _ ≤ _ := Finset.sum_le_sum fun g _ => hrow g

end BFAbsolute.Head.Pivot
