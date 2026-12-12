import BFAbsolute.Head.Numerics
import BFAbsolute.Prefix.WithoutReplacement
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Expect

namespace BFAbsolute.Head.Numerics

open Letter
open scoped BigOperators

/-- Each increment class has `k` distinct labels. -/
abbrev LabelOrder (k : ℕ) := Fin (3*k) ≃ Letter × Fin k

instance : Fintype Letter :=
  ⟨{up, down, small}, fun x => by cases x <;> simp⟩

private theorem card_letter : Fintype.card Letter = 3 := by decide

noncomputable def labelEquiv (k : ℕ) : LabelOrder k :=
  Fintype.equivOfCardEq (by simp [card_letter])

/-- The previous numerical enumeration, now as a finite type. -/
def wordSet (k : ℕ) : Finset (List Letter) := (words k k k).toFinset

abbrev TypeWord (k : ℕ) := ↥(wordSet k)

private theorem wordCounts {k : ℕ} (w : TypeWord k) (l : Letter) : w.val.count l = k := by
  have h := (mem_words_iff w.val k k k).mp (List.mem_toFinset.mp w.property)
  cases l
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem length_count (w : List Letter) :
    w.length = w.count up + w.count down + w.count small := by
  induction w with
  | nil => simp
  | cons x xs ih => cases x <;> simp_all <;> omega

private theorem length_word {k : ℕ} (w : TypeWord k) : w.val.length = 3*k := by
  rw [length_count, wordCounts, wordCounts, wordCounts]
  omega

/-- `words` stores paths backwards; its slots here are chronological. -/
def wordSlot {k : ℕ} (w : TypeWord k) (i : Fin (3*k)) : Letter :=
  w.val.reverse.get (i.cast (by simp [length_word w]))

private theorem ofFn_wordSlot {k : ℕ} (w : TypeWord k) :
    List.ofFn (wordSlot w) = w.val.reverse := by
  apply List.ext_getElem
  · simp [length_word]
  · intro n h₁ h₂
    simp [wordSlot]

private theorem count_ofFn {n : ℕ} (f : Fin n → Letter) (l : Letter) :
    (List.ofFn f).count l = Fintype.card {i // f i = l} := by
  rw [Fintype.card_subtype]
  change (List.ofFn f).count l = (Finset.univ.filter (fun i => f i = l)).val.card
  rw [Finset.filter_val]
  have he : ((Finset.univ : Finset (Fin n)).val.filter (fun i => f i = l)) =
      (Finset.univ.val.filter (fun i => l = f i)) :=
    Multiset.filter_congr (fun _ _ => eq_comm)
  rw [he, ← Multiset.countP_map f _ (l = ·), Fin.univ_val_map]
  exact (Multiset.coe_count l (List.ofFn f)).symm

private def labelClassEquiv {k : ℕ} (l : Letter) : {x : Letter × Fin k // x.1 = l} ≃ Fin k where
  toFun x := x.val.2
  invFun i := ⟨(l,i), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.property.symm rfl)
  right_inv _ := rfl

private theorem card_labelClass {k : ℕ} (p : LabelOrder k) (l : Letter) :
    Fintype.card {i // (p i).1 = l} = k := by
  simpa using Fintype.card_congr ((Equiv.subtypeEquivOfSubtype p).trans (labelClassEquiv l))

/-- Discard labels but retain the chronological class path (stored reversed). -/
def strip {k : ℕ} (p : LabelOrder k) : TypeWord k := by
  refine ⟨(List.ofFn (fun i => (p i).1)).reverse, List.mem_toFinset.mpr ?_⟩
  apply (mem_words_iff _ _ _ _).mpr
  simp only [List.count_reverse, count_ofFn, card_labelClass, and_self]

@[simp] theorem wordSlot_strip {k : ℕ} (p : LabelOrder k) (i : Fin (3*k)) :
    wordSlot (strip p) i = (p i).1 := by
  simp [wordSlot, strip]

private theorem word_ext {k : ℕ} {v w : TypeWord k}
    (h : ∀ i, wordSlot v i = wordSlot w i) : v = w := by
  apply Subtype.ext
  have he := congrArg List.ofFn (funext h)
  rw [ofFn_wordSlot, ofFn_wordSlot] at he
  simpa using congrArg List.reverse he

private noncomputable def classSlots {k : ℕ} (w : TypeWord k) (l : Letter) :
    {i // wordSlot w i = l} ≃ Fin k :=
  Fintype.equivOfCardEq (by rw [← count_ofFn, ofFn_wordSlot, List.count_reverse, wordCounts, Fintype.card_fin])

/-- A canonical (noncomputably chosen) lift, obtained by labelling the `k`
positions of each letter by `Fin k`. -/
noncomputable def liftWord {k : ℕ} (w : TypeWord k) : LabelOrder k :=
  (Equiv.sigmaFiberEquiv (wordSlot w)).symm.trans (Equiv.sigmaEquivProdOfEquiv (classSlots w))

@[simp] theorem liftWord_fst {k : ℕ} (w : TypeWord k) (i : Fin (3*k)) :
    (liftWord w i).1 = wordSlot w i := rfl

@[simp] theorem strip_liftWord {k : ℕ} (w : TypeWord k) : strip (liftWord w) = w := by
  apply word_ext
  intro i
  simp

/-- The fibre of *every* class path is equinumerous.  This equivalence
transports a labelling by matching the slots of each class in the two words. -/
noncomputable def labelFiberEquiv {k : ℕ} (w v : TypeWord k) :
    {p : LabelOrder k // strip p = w} ≃ {p : LabelOrder k // strip p = v} := by
  let t := (liftWord v).trans (liftWord w).symm
  let e : LabelOrder k ≃ LabelOrder k := Equiv.equivCongr t.symm (Equiv.refl _)
  refine e.subtypeEquiv ?_
  intro p
  have he (i : Fin (3*k)) : e p i = p (t i) := rfl
  have hs (i : Fin (3*k)) : wordSlot w (t i) = wordSlot v i := by
    rw [← liftWord_fst, ← liftWord_fst]
    simp [t]
  constructor
  · intro h
    apply word_ext
    intro i
    rw [wordSlot_strip, he, ← wordSlot_strip p, h, hs]
  · intro h
    apply word_ext
    intro i
    have hh := congrArg (fun q : TypeWord k => wordSlot q (t.symm i)) h
    change wordSlot (strip (e p)) (t.symm i) = wordSlot v (t.symm i) at hh
    rw [wordSlot_strip, he, Equiv.apply_symm_apply, ← hs, Equiv.apply_symm_apply] at hh
    simpa only [wordSlot_strip] using hh

/-- Forgetting uniformly shuffled labels produces the uniform distribution
on the exact type-word space, for any real observable. -/
theorem expect_strip (k : ℕ) (f : TypeWord k → ℝ) :
    (𝔼 p : LabelOrder k, f (strip p)) = 𝔼 w : TypeWord k, f w := by
  classical
  let w₀ := strip (labelEquiv k)
  let F := {p : LabelOrder k // strip p = w₀}
  letI : Nonempty F := ⟨⟨labelEquiv k, rfl⟩⟩
  let e : LabelOrder k ≃ TypeWord k × F :=
    (Equiv.sigmaFiberEquiv (@strip k)).symm.trans
      (Equiv.sigmaEquivProdOfEquiv (fun w => labelFiberEquiv w w₀))
  calc
    _ = 𝔼 x : TypeWord k × F, f x.1 := Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp

/-- The comparison increments in sixths. -/
def increment : Letter → ℤ
  | up => 2
  | down => -2
  | small => -1

private theorem height_eq_sum (w : List Letter) : height w = (w.map increment).sum := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [height, increment, ih] <;> omega

private theorem height_rev_ofFn {n : ℕ} (x : Fin n → Letter) :
    ((height (List.ofFn x).reverse : ℤ) : ℝ) = ∑ i, (increment (x i) : ℝ) := by
  rw [height_eq_sum, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn]
  push_cast
  rfl

private theorem peak_ofFn {n : ℕ} (x : Fin n → Letter) :
    (peak (List.ofFn x).reverse : ℝ) =
      Prefix.peak (Prefix.wordStep (fun i => (increment (x i) : ℝ))) n := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [Prefix.peak_succ, Prefix.height_wordStep_eq_sum_cast _ (le_refl _)]
    have hc : Prefix.peak (Prefix.wordStep (fun i : Fin (n+1) => (increment (x i) : ℝ))) n =
        Prefix.peak (Prefix.wordStep (fun i : Fin n => (increment (x i.castSucc) : ℝ))) n := by
      apply Prefix.peak_congr
      intro i hi
      simp [Prefix.wordStep, hi, Nat.lt_succ_of_lt hi, Fin.castSucc]
    have hcast (i : Fin (n+1)) : i.castLE (le_refl (n+1)) = i := Fin.ext rfl
    simp only [hcast]
    rw [hc, ← ih]
    have ht := height_rev_ofFn x
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat] at ht ⊢
    have hh : ((height (x (Fin.last n) :: (List.ofFn fun i : Fin n => x i.castSucc).reverse)).toNat : ℝ) =
        max (∑ i, (increment (x i) : ℝ)) 0 := by
      rw [← ht]
      generalize height (x (Fin.last n) :: (List.ofFn fun i : Fin n => x i.castSucc).reverse) = z
      rcases le_total 0 z with hz | hz
      · rw [max_eq_left (by exact_mod_cast hz)]
        exact_mod_cast Int.toNat_of_nonneg hz
      · rw [Int.toNat_of_nonpos hz, Nat.cast_zero, max_eq_right (by exact_mod_cast hz)]
    simp only [peak, Nat.cast_max, hh]
    have hp : (0 : ℝ) ≤ (peak (List.ofFn fun i : Fin n => x i.castSucc).reverse : ℝ) := by positivity
    rw [max_assoc, max_eq_right hp]

/-- The exact stop-loss expectation certified in the numerical block. -/
noncomputable def averageExcess (k u : ℕ) : ℝ := sumTail k u (2*k-u) / (total k : ℝ)

theorem averageExcess_eq_expect_word (k u : ℕ) :
    averageExcess k u = 𝔼 w : TypeWord k, (↑(peak w.val - u) : ℝ) := by
  classical
  rw [averageExcess, total_eq_length, sumTail_eq_excess, Fintype.expect_eq_sum_div_card,
    Fintype.card_coe]
  simp only [wordSet, List.toFinset_card_of_nodup (words_nodup _ _ _)]
  congr 1
  calc
    _ = ((words k k k).map (fun w => (↑(peak w - u) : ℝ))).sum := by
      norm_cast
      simp [List.map_map, Function.comp_def]
    _ = ∑ w ∈ wordSet k, (↑(peak w - u) : ℝ) :=
      (List.sum_toFinset _ (words_nodup _ _ _)).symm
    _ = ∑ x : TypeWord k, (↑(peak x.val - u) : ℝ) :=
      (Finset.sum_attach (wordSet k) (fun w => (↑(peak w - u) : ℝ))).symm

private theorem cast_excess (z u : ℕ) : (↑(z - u) : ℝ) = max ((z : ℝ) - u) 0 := by
  rcases le_total u z with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h))]

/-- The numerical word expectation is exactly the uniform labelled expectation;
`e` can choose any ordering of the three equal-sized classes. -/
theorem averageExcess_eq_expect_perm (k u : ℕ) (e : LabelOrder k) :
    averageExcess k u = 𝔼 σ : Equiv.Perm (Fin (3*k)),
      max (Prefix.peak (Prefix.wordStep (fun i => (increment (e (σ i)).1 : ℝ))) (3*k) - u) 0 := by
  classical
  rw [averageExcess_eq_expect_word, ← expect_strip]
  let relabel : LabelOrder k ≃ Equiv.Perm (Fin (3*k)) := Equiv.equivCongr (Equiv.refl _) e.symm
  apply Fintype.expect_equiv relabel
  intro p
  rw [cast_excess]
  have he (i : Fin (3*k)) : e (relabel p i) = p i := by simp [relabel]
  simp only [he]
  change max ((peak (List.ofFn (fun i => (p i).1)).reverse : ℝ) - u) 0 = _
  rw [peak_ofFn]

/-- The rational certificate and the real expression used by the labelled
prefix comparison use identical normalization. -/
theorem topRatio_cast_eq_labelled (k u : ℕ) (e : LabelOrder k) :
    (topRatio k u : ℝ) = (((cap k - 1 : ℕ) : ℝ) +
      (𝔼 σ : Equiv.Perm (Fin (3*k)),
        max (Prefix.peak (Prefix.wordStep (fun i => (increment (e (σ i)).1 : ℝ))) (3*k) - u) 0) /
        (threshold k - u : ℕ)) / k := by
  rw [← averageExcess_eq_expect_perm]
  simp [topRatio, averageExcess]

end BFAbsolute.Head.Numerics
