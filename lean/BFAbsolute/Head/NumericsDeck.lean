import BFAbsolute.Head.QuarterDeck
import BFAbsolute.Head.MajorizationPeak
import BFAbsolute.Head.MajorizationPadding
import BFAbsolute.Head.NumericsStrong
import BFAbsolute.Splice.Global
import Mathlib.Algebra.Order.GroupWithZero.Finset

namespace BFAbsolute.Head

open BFShared BFAbsolute.Prefix BFAbsolute.Head.Numerics
open scoped BigOperators

noncomputable section

/-- The two original virtual copies of the row set, then one extra zero copy. -/
abbrev DeckSlot (n k : ℕ) := Fin ((n + (k+k))+k)

private def deckReal {n k : ℕ} (i : Fin n) : DeckSlot n k :=
  (i.castAdd (k+k)).castAdd k

private def deckClass {n k : ℕ} (p : Letter × Fin k) : DeckSlot n k :=
  match p with
  | (.up, r) => (Fin.natAdd n (r.castAdd k)).castAdd k
  | (.down, r) => Fin.natAdd (n+(k+k)) r
  | (.small, r) => (Fin.natAdd n (Fin.natAdd k r)).castAdd k

private def deckTag {n k : ℕ} : DeckSlot n k → Option (Letter × Fin k) :=
  Fin.addCases (Fin.addCases (fun _ => none)
    (Fin.addCases (fun r => some (.up, r)) (fun r => some (.small, r))))
    (fun r => some (.down, r))

@[simp] private theorem tag_class {n k : ℕ} (p : Letter × Fin k) :
    deckTag (deckClass (n := n) p) = some p := by
  rcases p with ⟨l, r⟩
  cases l <;> simp [deckTag, deckClass, -Fin.natAdd_eq_addNat]

private theorem class_injective {n k : ℕ} : Function.Injective (@deckClass n k) := by
  intro p q h
  simpa using congrArg deckTag h

private theorem slot_cases {n k : ℕ} (i : DeckSlot n k) :
    (∃ a : Fin n, i = deckReal a) ∨ ∃ p : Letter × Fin k, i = deckClass p := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, rfl⟩
    | right i =>
      induction i using Fin.addCases with
      | left i => exact Or.inr ⟨(.up, i), rfl⟩
      | right i => exact Or.inr ⟨(.small, i), rfl⟩
  | right i => exact Or.inr ⟨(.down, i), rfl⟩

variable {I : Instance} (Q : QuarterDeck I)

/-- Row membership for real labels and each of the three virtual copies. -/
def QuarterDeck.deckRow : DeckSlot I.n (opt I) → Fin (opt I) :=
  Fin.addCases (Fin.addCases Q.pack (Fin.addCases id id)) id

@[simp] private theorem deckRow_real (a : Label I) : Q.deckRow (deckReal a) = Q.pack a := by
  simp [QuarterDeck.deckRow, deckReal]

@[simp] private theorem deckRow_class (p : Letter × Fin (opt I)) :
    Q.deckRow (deckClass p) = p.2 := by
  rcases p with ⟨l, r⟩
  cases l <;> simp [QuarterDeck.deckRow, deckClass, -Fin.natAdd_eq_addNat]

/-- Quarter-price augmented signed increments on the original deck. -/
def QuarterDeck.signed : Fin (I.n + (opt I + opt I)) → ℝ :=
  fun i => liftIncrement (raw I) Q.debits i + Q.fills i

/-- Scale to sixths and append one zero per row. -/
def QuarterDeck.deckInput : DeckSlot I.n (opt I) → ℝ :=
  Fin.addCases (fun i => 6 * Q.signed i) (fun _ => 0)

/-- The comparison puts 2, -2, -1 at the three distinguished slots of each
row. Each real label carries zero. -/
def deckComparison (n k : ℕ) (i : DeckSlot n k) : ℝ :=
  ((deckTag i).map (fun p => (increment p.1 : ℝ))).getD 0

@[simp] private theorem comparison_real {n k : ℕ} (a : Fin n) :
    deckComparison n k (deckReal a) = 0 := by
  simp [deckComparison, deckTag, deckReal]

@[simp] private theorem comparison_class {n k : ℕ} (p : Letter × Fin k) :
    deckComparison n k (deckClass p) = (increment p.1 : ℝ) := by simp [deckComparison]

private theorem input_real (a : Label I) :
    Q.deckInput (deckReal a) = 6 * (raw I a - (Q.rows (Q.pack a)).debit a) := by
  simp only [QuarterDeck.deckInput, deckReal, Fin.addCases_left]
  unfold QuarterDeck.signed
  have he : a.castAdd (opt I + opt I) = realIn (opt I + opt I) a := Fin.ext rfl
  rw [he, liftIncrement_realIn, ← he]
  simp [QuarterDeck.debits, QuarterDeck.fills]

private theorem input_up (r : Fin (opt I)) :
    Q.deckInput (deckClass (.up, r)) =
      6 * ((4 / 3 : ℝ) * (1 - rowLoad I Q.pack r) - (Q.rows r).debitFill) := by
  have hr : realLabel (Fin.natAdd I.n (r.castAdd (opt I))) = none := by
    simp [realLabel]
  simp [QuarterDeck.deckInput, deckClass, QuarterDeck.signed, liftIncrement, hr,
    QuarterDeck.debits, QuarterDeck.fills]
  ring

private theorem input_small (r : Fin (opt I)) :
    Q.deckInput (deckClass (.small, r)) = -(6 * (Q.rows r).unpaid) := by
  have hr : realLabel (Fin.natAdd I.n (Fin.natAdd (opt I) r)) = none := by
    simp [realLabel]
  simp [QuarterDeck.deckInput, deckClass, QuarterDeck.signed, liftIncrement, hr,
    QuarterDeck.debits, QuarterDeck.fills, -Fin.natAdd_eq_addNat]

@[simp] private theorem input_down (r : Fin (opt I)) : Q.deckInput (deckClass (.down, r)) = 0 := by
  simp [QuarterDeck.deckInput, deckClass]

/-- A fiber sum splits into actual labels in that optimal row and the three
specified virtual entries. -/
theorem QuarterDeck.fiber_sum (r : Fin (opt I)) (f : DeckSlot I.n (opt I) → ℝ) :
    (∑ i : {j // Q.deckRow j = r}, f i.1) =
      (∑ a ∈ optRow Q.pack r, f (deckReal a)) + f (deckClass (.up, r)) +
        f (deckClass (.small, r)) + f (deckClass (.down, r)) := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => Q.deckRow i = r)) (by simp) f,
    Finset.sum_filter]
  simp only [Fin.sum_univ_add]
  change (((∑ a : Label I, if Q.deckRow (deckReal a) = r then f (deckReal a) else 0) +
    ((∑ j : Fin (opt I), if Q.deckRow (deckClass (.up,j)) = r then f (deckClass (.up,j)) else 0) +
     (∑ j : Fin (opt I), if Q.deckRow (deckClass (.small,j)) = r then f (deckClass (.small,j)) else 0))) +
    (∑ j : Fin (opt I), if Q.deckRow (deckClass (.down,j)) = r then f (deckClass (.down,j)) else 0)) = _
  simp only [deckRow_real, deckRow_class, Finset.sum_ite_eq', Finset.mem_univ, if_true, optRow,
    Finset.sum_filter]
  ring

private theorem input_total (r : Fin (opt I)) :
    (∑ i : {j // Q.deckRow j = r}, Q.deckInput i.1) = -1 := by
  simp only [Q.fiber_sum, input_real, input_up, input_small, input_down, add_zero,
    ← Finset.mul_sum]
  have he : (∑ a ∈ optRow Q.pack r, (raw I a - (Q.rows (Q.pack a)).debit a)) =
      ∑ a ∈ optRow Q.pack r, (raw I a - (Q.rows r).debit a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [he]
  linarith only [(Q.rows r).total]

private theorem input_lower (i : DeckSlot I.n (opt I)) : -2 ≤ Q.deckInput i := by
  rcases slot_cases i with ⟨a, rfl⟩ | ⟨⟨l, r⟩, rfl⟩
  · rw [input_real]
    have h := (Q.rows (Q.pack a)).lower a (by simp [optRow])
    linarith only [h]
  · cases l
    · rw [input_up]
      linarith only [(Q.rows r).debitFill_le]
    · rw [input_down]
      norm_num
    · rw [input_small]
      linarith only [(Q.rows r).unpaid_le]

private theorem input_positive (r : Fin (opt I)) :
    (∑ i : {j // Q.deckRow j = r}, max (Q.deckInput i.1) 0) ≤ 2 := by
  have hm (z : ℝ) : max (6*z) 0 = 6 * max z 0 := by
    rw [mul_max_of_nonneg z 0 (by norm_num : (0 : ℝ) ≤ 6), mul_zero]
  have hfill : 0 ≤ 6 * ((4 / 3 : ℝ) * (1 - rowLoad I Q.pack r) - (Q.rows r).debitFill) := by
    linarith only [(Q.rows r).debitFill_le]
  have hsmall : -(6 * (Q.rows r).unpaid) ≤ 0 := by
    linarith only [(Q.rows r).unpaid_nonneg]
  rw [Q.fiber_sum r (fun i => max (Q.deckInput i) 0)]
  simp only [input_real, input_up, input_small, input_down, max_eq_left hfill,
    max_eq_right hsmall, max_self, hm, add_zero, ← Finset.mul_sum]
  have he : (∑ a ∈ optRow Q.pack r, max (raw I a - (Q.rows (Q.pack a)).debit a) 0) =
      ∑ a ∈ optRow Q.pack r, Prefix.posPart (raw I a - (Q.rows r).debit a) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
    rfl
  rw [he]
  linarith only [(Q.rows r).positive]

/-- Row-fiber convex comparison of the scaled padded deck with its exact
three-entry palette. No distributional statement about BF tails is used. -/
theorem QuarterDeck.fiber_hull (r : Fin (opt I)) :
    (fun i : {j // Q.deckRow j = r} => Q.deckInput i.1) ∈ convexHull ℝ
      (Set.range fun σ : Equiv.Perm {j // Q.deckRow j = r} =>
        (fun i => deckComparison I.n (opt I) i.1) ∘ σ) := by
  classical
  let atClass (l : Letter) : {i // Q.deckRow i = r} := ⟨deckClass (l,r), by simp⟩
  have hinj : Function.Injective atClass := fun a b h =>
    congrArg Prod.fst (class_injective (congrArg Subtype.val h))
  apply mem_orbitHull_of_three_entries (ip := atClass .up) (ia := atClass .down)
    (ib := atClass .small) (p := 2) (a := -2) (b := -1)
  · exact fun h => by cases hinj h
  · exact fun h => by cases hinj h
  · exact fun h => by cases hinj h
  · simp [atClass, increment]
  · simp [atClass, increment]
  · simp [atClass, increment]
  · intro i hp ha hb
    rcases slot_cases i.val with ⟨a, h⟩ | ⟨⟨l, j⟩, h⟩
    · simp [h]
    · have hj : j = r := by simpa [h] using i.property
      subst j
      have he : i = atClass l := Subtype.ext h
      cases l
      · exact (hp he).elim
      · exact (ha he).elim
      · exact (hb he).elim
  · rw [input_total Q, Q.fiber_sum]
    norm_num [increment]
  · intro i
    exact input_lower Q i.1
  · exact input_positive Q r

private theorem permPeak_six {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    permPeak (fun i => 6 * x i) σ = 6 * permPeak x σ := by
  have he (t : ℕ) (ht : t ∈ Finset.range (n+1)) :
      height (wordStep (fun i => 6 * x (σ i))) t = 6 * height (wordStep (fun i => x (σ i))) t := by
    have ht' : t ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    rw [height_wordStep_eq_sum_cast _ ht', height_wordStep_eq_sum_cast _ ht', Finset.mul_sum]
  unfold permPeak Prefix.peak
  rw [Finset.mul₀_sup' (by norm_num : (0 : ℝ) < 6)]
  exact Finset.sup'_congr _ rfl he

private theorem peakFunctional_cast {n m : ℕ} (h : n = m) (x : Fin n → ℝ) (φ : ℝ → ℝ) :
    peakFunctional φ (fun i : Fin m => x (i.cast h.symm)) = peakFunctional φ x := by
  subst m
  rfl

/-- Projection deletes the real coordinates of the comparison (all zeros),
retaining precisely the three virtual classes of labels. -/
theorem peakFunctional_deckComparison (n k : ℕ) (φ : ℝ → ℝ) (e : LabelOrder k) :
    peakFunctional φ (deckComparison n k) =
      peakFunctional φ (fun i => (increment (e i).1 : ℝ)) := by
  have hs : (n+(k+k))+k = 3*k+n := by omega
  let emb : Fin (3*k) ↪ Fin (3*k+n) :=
    ⟨fun i => (deckClass (n := n) (e i)).cast hs,
      fun _ _ h => e.injective (class_injective (Fin.cast_injective _ h))⟩
  let y (i : Fin (3*k+n)) := deckComparison n k (i.cast hs.symm)
  rw [← peakFunctional_cast hs _ φ]
  apply peakFunctional_eq_of_zero_extension φ emb (y := y)
  · intro i
    simp [y, emb]
  · intro j hj
    rcases slot_cases (j.cast hs.symm) with ⟨a, ha⟩ | ⟨p, hp⟩
    · simp [y, ha]
    · exfalso
      apply hj
      refine ⟨e.symm p, ?_⟩
      change (deckClass (e (e.symm p))).cast hs = j
      simp [← hp]

private def stop (u x : ℝ) : ℝ := max (x-u) 0

private theorem stop_monotone (u : ℝ) : Monotone (stop u) := by
  intro a b h
  exact max_le_max_right _ (sub_le_sub_right h u)

private theorem stop_convex (u : ℝ) : ConvexOn ℝ Set.univ (stop u) := by
  refine (((convexOn_id convex_univ).add_const (-u)).sup (convexOn_const 0 convex_univ)).congr ?_
  intro x _
  show max (x + -u) 0 = max (x-u) 0
  rw [sub_eq_add_neg]

/-- Compare the expected positive part of the amplified augmented peak with
that of the specified labelled three-class walk. -/
theorem QuarterDeck.stop_le_labelled (u : ℝ) (e : LabelOrder (opt I)) :
    (𝔼 σ : Equiv.Perm (Fin (I.n + (opt I + opt I))),
      max (6 * permPeak Q.signed σ - u) 0) ≤
    𝔼 σ : Equiv.Perm (Fin (3*opt I)),
      max (Prefix.peak (wordStep (fun i => (increment (e (σ i)).1 : ℝ))) (3*opt I) - u) 0 := by
  have h := peakFunctional_le_of_row_fibers Q.deckRow (stop_monotone u) (stop_convex u)
    (Q.fiber_hull)
  rw [peakFunctional_deckComparison _ _ _ e] at h
  have he : peakFunctional (stop u) Q.deckInput =
      peakFunctional (stop u) (fun i => 6 * Q.signed i) := peakFunctional_zero_pad _ _
  rw [he, peakFunctional, peakFunctional] at h
  simp only [stop, permPeak_six] at h
  simpa only [permPeak] using h

/-- Actual ratios for 9 through 14 optimal bins, conditional only on the
separately supplied deterministic Dósa–Sgall cap. -/
theorem ratio_nine_through_fourteen (hdet : External.DosaSgall) (I : Instance)
    (lo : 9 ≤ opt I) (hi : opt I ≤ 14) : ratio I ≤ (809/500 : ℝ) := by
  obtain ⟨Q⟩ := quarter_deck_exists I
  let e := labelEquiv (opt I)
  obtain ⟨u, hC, hu, hratio⟩ := labelled_rows9through14_strong (opt I) lo hi e
  have hB (π : Order I) : bins I π ≤ cap (opt I) := hdet I π
  have hb := Q.top_bill (cap (opt I)) hC hB (u : ℝ) hu
  have hcmp := Q.stop_le_labelled (u : ℝ) e
  have hp : (0 : ℝ) < (opt I : ℝ) := by exact_mod_cast (opt_spec I).1
  refine (div_le_div_of_nonneg_right (hb.trans ?_) hp.le).trans hratio.le
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hu.le)
  exact hcmp

end

end BFAbsolute.Head
