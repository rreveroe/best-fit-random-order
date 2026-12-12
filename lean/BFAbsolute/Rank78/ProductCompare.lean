import BFAbsolute.Rank78.Clock
import BFAbsolute.Rank78.SingleLabel
import Mathlib.Order.Interval.Finset.Nat

/-! Exact finite product replacement at a fixed clock cutoff. -/

namespace BFAbsolute.Rank78

open scoped BigOperators

noncomputable section

universe u v

/-- Normalized counting is monotone, including on the empty sample space. -/
theorem finiteMean_mono {A : Type*} [Fintype A] {f g : A → ℝ}
    (h : ∀ x, f x ≤ g x) : finiteMean f ≤ finiteMean g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem finiteMean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    finiteMean (fun x => f (e x)) = finiteMean f := by
  have hsum : (∑ a : A, f (e a)) = ∑ b : B, f b := Fintype.sum_equiv e _ _ fun _ => rfl
  unfold finiteMean
  rw [hsum, Fintype.card_congr e]

theorem finiteMean_const {A : Type*} [Fintype A] [Nonempty A] (r : ℝ) :
    finiteMean (fun _ : A => r) = r := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := A))
  simp only [finiteMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hc]

/-- Exact iterated mean, with no nonemptiness assumption. -/
theorem finiteMean_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    finiteMean f = finiteMean (fun a => finiteMean (fun b => f (a, b))) := by
  unfold finiteMean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm (Fintype.card B : ℝ) (Fintype.card A : ℝ)]

theorem finiteMean_prod_right {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    finiteMean f = finiteMean (fun b => finiteMean (fun a => f (a, b))) := by
  calc
    _ = finiteMean (fun x : B × A => f (x.2, x.1)) :=
      (finiteMean_equiv (Equiv.prodComm B A) f).symm
    _ = _ := finiteMean_prod _

theorem finiteMean_fin_cons {n : ℕ} (A : Fin (n + 1) → Type u) [∀ i, Fintype (A i)]
    (f : (∀ i, A i) → ℝ) :
    finiteMean f = finiteMean (fun a : A 0 => finiteMean (fun x => f (Fin.cons a x))) := by
  calc
    _ = finiteMean (fun x => f (Fin.consEquiv A x)) := (finiteMean_equiv (Fin.consEquiv A) f).symm
    _ = _ := finiteMean_prod _

theorem finiteMean_fin_cons_right {n : ℕ} (A : Fin (n + 1) → Type u) [∀ i, Fintype (A i)]
    (f : (∀ i, A i) → ℝ) :
    finiteMean f = finiteMean (fun x => finiteMean (fun a : A 0 => f (Fin.cons a x))) := by
  calc
    _ = finiteMean (fun x => f (Fin.consEquiv A x)) := (finiteMean_equiv (Fin.consEquiv A) f).symm
    _ = _ := finiteMean_prod_right _

/-- Replace independent summands one at a time. The two draws at a coordinate
can have different finite sample spaces. The local hypothesis is pointwise
in the sum of all the other contributions, not just at the original offset. -/
theorem finiteMean_sum_le_of_pointwise :
    ∀ {n : ℕ} (A : Fin n → Type u) (B : Fin n → Type v)
      [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
      (a : ∀ i, A i → ℝ) (b : ∀ i, B i → ℝ) (f : ℝ → ℝ) (z : ℝ),
      (∀ i x, finiteMean (fun s => f (x + a i s)) ≤ finiteMean (fun s => f (x + b i s))) →
        finiteMean (fun s : ∀ i, A i => f (z + ∑ i, a i (s i))) ≤
        finiteMean (fun s : ∀ i, B i => f (z + ∑ i, b i (s i))) := by
  classical
  intro n
  induction n with
  | zero =>
      intro A B instA instB a b f z h
      letI : Nonempty (∀ i, A i) := ⟨fun i => Fin.elim0 i⟩
      letI : Nonempty (∀ i, B i) := ⟨fun i => Fin.elim0 i⟩
      simp only [Fin.sum_univ_zero, add_zero, finiteMean_const, le_refl]
  | succ n ih =>
      intro A B instA instB a b f z h
      letI : ∀ i : Fin n, Fintype (A i.succ) := fun i => instA i.succ
      letI : ∀ i : Fin n, Fintype (B i.succ) := fun i => instB i.succ
      let atail (x : ∀ i : Fin n, A i.succ) := ∑ i, a i.succ (x i)
      let btail (x : ∀ i : Fin n, B i.succ) := ∑ i, b i.succ (x i)
      calc
        _ = finiteMean (fun x => finiteMean (fun s : A 0 => f (z + (a 0 s + atail x)))) := by
          rw [finiteMean_fin_cons_right A]
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, atail]
        _ ≤ finiteMean (fun x => finiteMean (fun s : B 0 => f (z + (b 0 s + atail x)))) := by
          apply finiteMean_mono
          intro x
          simpa only [add_assoc, add_left_comm, add_comm] using h 0 (z + atail x)
        _ = finiteMean (fun s : B 0 => finiteMean (fun x => f ((z + b 0 s) + atail x))) := by
          rw [← finiteMean_prod_right (fun p : B 0 × (∀ i : Fin n, A i.succ) =>
            f (z + (b 0 p.1 + atail p.2))), finiteMean_prod]
          simp only [add_assoc]
        _ ≤ finiteMean (fun s : B 0 => finiteMean (fun x => f ((z + b 0 s) + btail x))) := by
          apply finiteMean_mono
          intro s
          exact ih (fun i => A i.succ) (fun i => B i.succ) (fun i => a i.succ)
            (fun i => b i.succ) f (z + b 0 s) (fun i => h i.succ)
        _ = _ := by
          rw [finiteMean_fin_cons B]
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, btail, add_assoc]

/-- The numerator of the exact window mass is the truncated subtraction `q - a`. -/
theorem clockWindow_card {m q : ℕ} (hq : q ≤ m) (a : ℕ) :
    (Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < q)).card = q - a := by
  have he : (Finset.univ.filter (fun j : Fin m => a ≤ j.val ∧ j.val < q)).map
      Fin.valEmbedding = Finset.Ico a q := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      exact ⟨⟨j, lt_of_lt_of_le hj.2 hq⟩, hj, rfl⟩
  rw [← Finset.card_map (f := Fin.valEmbedding), he, Nat.card_Ico]

private theorem finiteMean_ite_count {A : Type*} [Fintype A] [Nonempty A]
    (P : A → Prop) [DecidablePred P] (r s : ℝ) :
    finiteMean (fun j => if P j then s else r) =
      (1 - ((Finset.univ.filter P).card : ℝ) / Fintype.card A) * r +
        (((Finset.univ.filter P).card : ℝ) / Fintype.card A) * s := by
  have he (j : A) : (if P j then s else r) = r + (if P j then s - r else 0) := by
    by_cases hj : P j <;> simp [hj] <;> ring
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := A))
  simp only [finiteMean, he, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hc] <;> ring

/-- Exact two-value mean at the window, including empty windows. -/
theorem finiteMean_clockWindow_ite {m q : ℕ} (hm : 0 < m) (hq : q ≤ m) (a : ℕ)
    (r s : ℝ) :
    finiteMean (fun j : Fin m => if a ≤ j.val ∧ j.val < q then s else r) =
      (1 - ((q - a : ℕ) : ℝ) / m) * r + (((q - a : ℕ) : ℝ) / m) * s := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [finiteMean_ite_count, clockWindow_card hq, Fintype.card_fin]

/-- Exact two-value mean at the prefix. -/
theorem finiteMean_clockPrefix_ite {m q : ℕ} (hm : 0 < m) (hq : q ≤ m) (r s : ℝ) :
    finiteMean (fun j : Fin m => if j.val < q then s else r) =
      (1 - (q : ℝ) / m) * r + ((q : ℝ) / m) * s := by
  simpa only [Nat.zero_le, true_and, Nat.sub_zero] using finiteMean_clockWindow_ite hm hq 0 r s

/-- The two indicators use the very same tick in the actual sample. The time
window is `(a/m, q/m]` at the right-endpoint convention of `Clock.lean`. -/
def clockNestedIncrement {m : ℕ} (a q : ℕ) (w c : ℝ) (j : Fin m) : ℝ :=
  (if j.val < q then w else 0) + (if a ≤ j.val ∧ j.val < q then c else 0)

/-- Comparison law: independent ticks for the prefix and the window. -/
def clockIndependentIncrement {m : ℕ} (a q : ℕ) (w c : ℝ) (j : Fin m × Fin m) : ℝ :=
  (if j.1.val < q then w else 0) + (if a ≤ j.2.val ∧ j.2.val < q then c else 0)

theorem finiteMean_clockNested {m q : ℕ} (hm : 0 < m) (hq : q ≤ m) (a : ℕ)
    (f : ℝ → ℝ) (z w c : ℝ) :
    finiteMean (fun j : Fin m => f (z + clockNestedIncrement a q w c j)) =
      nestedMean f z w c ((q : ℝ) / m) (((q - a : ℕ) : ℝ) / m) := by
  have he (j : Fin m) : f (z + clockNestedIncrement a q w c j) =
      (if j.val < q then f (z + w) else f z) +
      (if a ≤ j.val ∧ j.val < q then f (z + w + c) - f (z + w) else 0) := by
    by_cases hj : j.val < q <;> by_cases ha : a ≤ j.val <;>
      simp [clockNestedIncrement, hj, ha, add_assoc] <;> ring
  calc
    _ = finiteMean (fun j : Fin m => if j.val < q then f (z + w) else f z) +
        finiteMean (fun j : Fin m =>
          if a ≤ j.val ∧ j.val < q then f (z + w + c) - f (z + w) else 0) := by
      simp only [finiteMean, he, Finset.sum_add_distrib, add_div]
    _ = _ := by
      rw [finiteMean_clockPrefix_ite hm hq, finiteMean_clockWindow_ite hm hq]
      unfold nestedMean
      ring

theorem finiteMean_clockIndependent {m q : ℕ} (hm : 0 < m) (hq : q ≤ m) (a : ℕ)
    (f : ℝ → ℝ) (z w c : ℝ) :
    finiteMean (fun j : Fin m × Fin m => f (z + clockIndependentIncrement a q w c j)) =
      independentMean f z w c ((q : ℝ) / m) (((q - a : ℕ) : ℝ) / m) := by
  rw [finiteMean_prod_right]
  have he (j : Fin m) :
      finiteMean (fun i : Fin m => f (z + clockIndependentIncrement a q w c (i, j))) =
        if a ≤ j.val ∧ j.val < q then
          (1 - (q : ℝ) / m) * f (z + c) + ((q : ℝ) / m) * f (z + w + c)
        else (1 - (q : ℝ) / m) * f z + ((q : ℝ) / m) * f (z + w) := by
    by_cases hj : a ≤ j.val ∧ j.val < q
    · rw [if_pos hj, ← finiteMean_clockPrefix_ite hm hq]
      apply congrArg finiteMean
      funext i
      by_cases hi : i.val < q <;> simp [clockIndependentIncrement, hj, hi, add_assoc]
    · rw [if_neg hj, ← finiteMean_clockPrefix_ite hm hq]
      apply congrArg finiteMean
      funext i
      by_cases hi : i.val < q <;> simp [clockIndependentIncrement, hj, hi]
  simp_rw [he]
  exact finiteMean_clockWindow_ite hm hq a _ _

/-- Local mesh replacement. A nonpositive weight can retain coefficient `3`;
all weights at most one can use the common inflation `4 - q/m`. -/
theorem finiteMean_clockNested_le_independent {m q : ℕ} (hm : 0 < m) (hq : q ≤ m) (a : ℕ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) (z : ℝ)
    {w d : ℝ} (hw : a < q → w ≤ 1)
    (hd : a < q → (if w ≤ 0 then 3 else 4 - (q : ℝ) / m) ≤ d) :
    finiteMean (fun j : Fin m => f (z + clockNestedIncrement a q w 3 j)) ≤
      finiteMean (fun j : Fin m × Fin m => f (z + clockIndependentIncrement a q w d j)) := by
  by_cases ha' : q ≤ a
  · rw [finiteMean_clockNested hm hq, finiteMean_clockIndependent hm hq,
      Nat.sub_eq_zero_of_le ha']
    simp [nestedMean, independentMean]
  have ha : a < q := lt_of_not_ge ha'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (q : ℝ) ≤ m := by exact_mod_cast hq
  have ht0 : 0 ≤ (q : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm'.le
  have ht1 : (q : ℝ) / m ≤ 1 := (div_le_iff₀ hm').2 (by simpa only [one_mul] using hq')
  have hp : 0 ≤ ((q - a : ℕ) : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm'.le
  let c : ℝ := if w ≤ 0 then 3 else 4 - (q : ℝ) / m
  calc
    _ ≤ finiteMean (fun j : Fin m × Fin m => f (z + clockIndependentIncrement a q w c j)) := by
      rw [finiteMean_clockNested hm hq, finiteMean_clockIndependent hm hq]
      by_cases hw0 : w ≤ 0
      · simpa only [c, if_pos hw0] using
          nested_le_independent_of_nonpos hf z hw0 (by norm_num : (0 : ℝ) ≤ 3) ht1 hp
      · simpa only [c, if_neg hw0] using
          nested_le_inflated_of_nonneg hf hmono z (le_of_lt (lt_of_not_ge hw0)) (hw ha) ht0 ht1 hp
    _ ≤ _ := by
      apply finiteMean_mono
      intro j
      apply hmono
      unfold clockIndependentIncrement
      by_cases hj : a ≤ j.2.val ∧ j.2.val < q
      · simp only [if_pos hj]
        exact add_le_add_left (add_le_add_left (hd ha) _) _
      · simp only [if_neg hj, le_refl]

/-- Tensorized mesh replacement at an arbitrary fixed offset. Set `a i ≥ q`
for an unmarked coordinate. The target has two independently drawn ticks at
each coordinate, independently of every other coordinate. -/
theorem finiteMean_clockProduct_le {n m q : ℕ} (hm : 0 < m) (hq : q ≤ m)
    (a : Fin n → ℕ) (w d : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) (z : ℝ)
    (hw : ∀ i, a i < q → w i ≤ 1)
    (hd : ∀ i, a i < q → (if w i ≤ 0 then 3 else 4 - (q : ℝ) / m) ≤ d i) :
    finiteMean (fun s : Fin n → Fin m =>
      f (z + ∑ i, clockNestedIncrement (a i) q (w i) 3 (s i))) ≤
    finiteMean (fun s : Fin n → Fin m × Fin m =>
      f (z + ∑ i, clockIndependentIncrement (a i) q (w i) (d i) (s i))) :=
  finiteMean_sum_le_of_pointwise (fun _ => Fin m) (fun _ => Fin m × Fin m)
    (fun i => clockNestedIncrement (a i) q (w i) 3)
    (fun i => clockIndependentIncrement (a i) q (w i) (d i)) f z
    (fun i x => finiteMean_clockNested_le_independent hm hq (a i) hf hmono x (hw i) (hd i))

/-- Split off the specified label, leaving a product of the other ticks and
an independent priority. No event determined by Best Fit is used. -/
def clockPivotEquiv {n m : ℕ} (pivot : Fin (n + 1)) :
    (Fin m × ((Fin n → Fin m) × Equiv.Perm (Fin (n + 1)))) ≃ ClockSample (n + 1) m :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Fin.insertNthEquiv (fun _ => Fin m) pivot).prodCongr (Equiv.refl _))

/-- The full clock mean is the mean over the specified tick followed by the
mean over all remaining coordinates (including priority). -/
theorem clockMean_splitPivot {n m : ℕ} (pivot : Fin (n + 1))
    (g : ClockSample (n + 1) m → ℝ) :
    finiteMean g = finiteMean (fun j : Fin m =>
      finiteMean (fun s : (Fin n → Fin m) × Equiv.Perm (Fin (n + 1)) =>
        g (pivot.insertNth j s.1, s.2))) := by
  calc
    _ = finiteMean (fun x => g (clockPivotEquiv pivot x)) :=
      (finiteMean_equiv (clockPivotEquiv pivot) g).symm
    _ = _ := finiteMean_prod _

/-- For a tick-only score, the full mean is an outer mean over the specified
pivot tick, with unrestricted product means at each outer value. -/
theorem clockMean_splitPivot_tickOnly {n m : ℕ} (pivot : Fin (n + 1))
    (g : (Fin (n + 1) → Fin m) → ℝ) :
    finiteMean (fun x : ClockSample (n + 1) m => g x.1) =
      finiteMean (fun j : Fin m => finiteMean (fun s : Fin n → Fin m => g (pivot.insertNth j s))) := by
  letI : Nonempty (Equiv.Perm (Fin (n + 1))) := ⟨Equiv.refl _⟩
  rw [clockMean_splitPivot pivot]
  simp only [finiteMean_prod, finiteMean_const]

/-- The fiber of a fixed tick has the exact unrestricted product law on the
other ticks and priority. -/
def clockPivotFiberEquiv {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m) :
    ((Fin n → Fin m) × Equiv.Perm (Fin (n + 1))) ≃
      {x : ClockSample (n + 1) m // x.1 pivot = j} where
  toFun x := ⟨(pivot.insertNth j x.1, x.2), by simp⟩
  invFun x := (pivot.removeNth x.val.1, x.val.2)
  left_inv x := by
    apply Prod.ext
    · change pivot.removeNth (α := fun _ => Fin m) (pivot.insertNth (α := fun _ => Fin m) j x.1) = x.1
      simp
    · rfl
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · change pivot.insertNth j (pivot.removeNth x.val.1) = x.val.1
      calc
        _ = pivot.insertNth (x.val.1 pivot) (pivot.removeNth x.val.1) :=
          congrArg (fun c : Fin m => pivot.insertNth (α := fun _ => Fin m) c (pivot.removeNth x.val.1)) x.property.symm
        _ = _ := Fin.insertNth_self_removeNth pivot x.val.1
    · rfl

/-- Priority can be discarded for tick-only quantities in a specified tick fiber. -/
theorem clockPivotFiber_mean {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (g : (Fin (n + 1) → Fin m) → ℝ) :
    finiteMean (fun x : {x : ClockSample (n + 1) m // x.1 pivot = j} => g x.val.1) =
      finiteMean (fun s : Fin n → Fin m => g (pivot.insertNth j s)) := by
  classical
  letI : Nonempty (Equiv.Perm (Fin (n + 1))) := ⟨Equiv.refl _⟩
  calc
    _ = finiteMean (fun s : (Fin n → Fin m) × Equiv.Perm (Fin (n + 1)) =>
        g (pivot.insertNth j s.1)) := (finiteMean_equiv (clockPivotFiberEquiv pivot j) _).symm
    _ = _ := by rw [finiteMean_prod]; simp only [finiteMean_const]

/-- Fixed-pivot comparison: the pivot contributes its full weight and one
actual window hit at its own tick. Replace the other labels on their
unrestricted product, then replace the pivot prefix by a fresh independent
draw and retain a deterministic inflated window contribution for the pivot. -/
theorem clockPivotFiber_mean_le {n m : ℕ} (pivot : Fin (n + 1)) (j : Fin m)
    (a : Fin (n + 1) → ℕ) (w : Fin (n + 1) → ℝ) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) (z : ℝ)
    (ha : a pivot ≤ j.val) (hw : ∀ i, a i ≤ j.val → w i ≤ 1) :
    let q := j.val + 1
    let d := 4 - (q : ℝ) / m
    finiteMean (fun x : {x : ClockSample (n + 1) m // x.1 pivot = j} =>
      f (z + ∑ i, clockNestedIncrement (a i) q (w i) 3 (x.val.1 i))) ≤
    finiteMean (fun s : Fin m × (Fin n → Fin m × Fin m) =>
      f (z + (if s.1.val < q then w pivot else 0) + d +
        ∑ i, clockIndependentIncrement (a (pivot.succAbove i)) q (w (pivot.succAbove i)) d
          (s.2 i))) := by
  classical
  dsimp only
  let q := j.val + 1
  let t : ℝ := (q : ℝ) / m
  let d : ℝ := 4 - t
  have hq : q ≤ m := j.isLt
  have hjq : j.val < q := Nat.lt_succ_self _
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (q : ℝ) ≤ m := by exact_mod_cast hq
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hm'.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hm').2 (by simpa only [one_mul] using hq')
  have hd (v : ℝ) : (if v ≤ 0 then 3 else d) ≤ d := by
    by_cases hv : v ≤ 0
    · rw [if_pos hv]
      dsimp [d]
      linarith only [ht1]
    · simp only [if_neg hv, le_refl]
  let rest (s : Fin n → Fin m × Fin m) := ∑ i,
    clockIndependentIncrement (a (pivot.succAbove i)) q (w (pivot.succAbove i)) d (s i)
  calc
    _ = finiteMean (fun s : Fin n → Fin m =>
        f ((z + w pivot + 3) + ∑ i,
          clockNestedIncrement (a (pivot.succAbove i)) q (w (pivot.succAbove i)) 3 (s i))) := by
      rw [clockPivotFiber_mean pivot j (fun x =>
        f (z + ∑ i, clockNestedIncrement (a i) q (w i) 3 (x i)))]
      apply congrArg finiteMean
      funext s
      rw [Fin.sum_univ_succAbove _ pivot]
      simp [clockNestedIncrement, hjq, ha, add_assoc]
    _ ≤ finiteMean (fun s : Fin n → Fin m × Fin m => f ((z + w pivot + 3) + rest s)) := by
      apply finiteMean_clockProduct_le hm hq _ _ _ hf hmono
      · intro i hi
        exact hw (pivot.succAbove i) (Nat.lt_succ_iff.mp hi)
      · intro i _
        exact hd (w (pivot.succAbove i))
    _ ≤ _ := by
      rw [finiteMean_prod_right]
      apply finiteMean_mono
      intro s
      have hh := self_le_independent hf hmono (z + rest s) (hw pivot ha) ht0 ht1
      have he :
          finiteMean (fun k : Fin m => f (z + (if k.val < q then w pivot else 0) + d + rest s)) =
            (1 - t) * f (z + rest s + 3 + (1 - t) * 1) +
              t * f (z + rest s + w pivot + 3 + (1 - t) * 1) := by
        calc
          _ = finiteMean (fun k : Fin m =>
              if k.val < q then f (z + rest s + w pivot + 3 + (1 - t) * 1)
              else f (z + rest s + 3 + (1 - t) * 1)) := by
            apply congrArg finiteMean
            funext k
            by_cases hk : k.val < q <;> simp only [hk, if_true, if_false] <;>
              apply congrArg f <;> dsimp [d] <;> ring
          _ = _ := finiteMean_clockPrefix_ite hm hq _ _
      change f ((z + w pivot + 3) + rest s) ≤
        finiteMean (fun k : Fin m => f (z + (if k.val < q then w pivot else 0) + d + rest s))
      rw [he]
      simpa only [add_assoc, add_left_comm, add_comm] using hh

end

end BFAbsolute.Rank78
