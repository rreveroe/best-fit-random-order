import BFAbsolute.Rank78.Clock

/-! Counting on the fibers of a finite reverse clock, without any collision condition. -/

namespace BFAbsolute.Rank78

noncomputable section

/-- At reverse cutoff `s`, each rank below `s` is hidden and each other rank is revealed. -/
def clockReveal {n m : ℕ} (s : ℕ) (x : Fin n → Fin m) : Fin n → Option (Fin m) :=
  fun i => if (x i).val < s then none else some (x i)

theorem clockReveal_eq_iff {n m : ℕ} (s : ℕ) (x y : Fin n → Fin m) :
    clockReveal s y = clockReveal s x ↔
      ∀ i, if (x i).val < s then (y i).val < s else y i = x i := by
  constructor
  · intro h i
    have he := congrFun h i
    by_cases hx : (x i).val < s
    · rw [if_pos hx]
      by_contra hy
      simpa [clockReveal, hx, hy] using he
    · rw [if_neg hx]
      by_cases hy : (y i).val < s
      · simp [clockReveal, hx, hy] at he
      · simpa [clockReveal, hx, hy] using he
  · intro h
    funext i
    by_cases hx : (x i).val < s
    · have hy : (y i).val < s := by simpa [hx] using h i
      simp [clockReveal, hx, hy]
    · have he : y i = x i := by simpa [hx] using h i
      simp [clockReveal, he]

/-- Reverse information refines as the cutoff decreases. -/
theorem clockReveal_eq_of_le {n m q s : ℕ} (hqs : q ≤ s) {x y : Fin n → Fin m}
    (h : clockReveal q y = clockReveal q x) : clockReveal s y = clockReveal s x := by
  have hq := (clockReveal_eq_iff q x y).mp h
  refine (clockReveal_eq_iff s x y).mpr fun i => ?_
  by_cases hi : (x i).val < q
  · have hy : (y i).val < q := by simpa [hi] using hq i
    rw [if_pos (hi.trans_le hqs)]
    exact hy.trans_le hqs
  · have he : y i = x i := by simpa [hi] using hq i
    by_cases hs : (x i).val < s
    · simp [hs, he]
    · simpa [hs] using he

/-- A nonempty reveal fiber, indexed by one tick assignment giving that revelation. -/
abbrev ClockRevealFiber {n m : ℕ} (x : Fin n → Fin m) (s : ℕ) :=
  {y : Fin n → Fin m // clockReveal s y = clockReveal s x}

/-- The only coordinates still free on the reveal fiber. -/
abbrev ClockHiddenLabel {n m : ℕ} (x : Fin n → Fin m) (s : ℕ) :=
  {i : Fin n // (x i).val < s}

/-- Fill the hidden coordinates from the product, leaving the revealed ones unchanged. -/
def clockFillReveal {n m s : ℕ} (x : Fin n → Fin m) (hsm : s ≤ m)
    (z : ClockHiddenLabel x s → Fin s) (i : Fin n) : Fin m :=
  if hi : (x i).val < s then Fin.castLE hsm (z ⟨i, hi⟩) else x i

theorem clockReveal_fill {n m s : ℕ} (x : Fin n → Fin m) (hsm : s ≤ m)
    (z : ClockHiddenLabel x s → Fin s) : clockReveal s (clockFillReveal x hsm z) = clockReveal s x := by
  refine (clockReveal_eq_iff s x (clockFillReveal x hsm z)).mpr fun i => ?_
  by_cases hi : (x i).val < s
  · simpa [clockFillReveal, hi] using (z ⟨i, hi⟩).isLt
  · simp [clockFillReveal, hi]

/-- An exact bijection: visible coordinates are frozen and each hidden coordinate ranges
freely over `Fin s`. This includes the cases where no coordinates, or all coordinates, are hidden. -/
def clockRevealProductEquiv {n m s : ℕ} (x : Fin n → Fin m) (hsm : s ≤ m) :
    ClockRevealFiber x s ≃ (ClockHiddenLabel x s → Fin s) where
  toFun y i := ⟨(y.val i.val).val, by
    have h := (clockReveal_eq_iff s x y.val).mp y.property i.val
    simpa [i.property] using h⟩
  invFun z := ⟨clockFillReveal x hsm z, clockReveal_fill x hsm z⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    by_cases hi : (x i).val < s
    · apply Fin.ext
      simp [clockFillReveal, hi]
    · have he := (clockReveal_eq_iff s x y.val).mp y.property i
      simp only [if_neg hi] at he
      simpa [clockFillReveal, hi] using he.symm
  right_inv z := by
    funext i
    apply Fin.ext
    simp [clockFillReveal, i.property]

private theorem finiteMean_comp_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (f : B → ℝ) : finiteMean (fun a => f (e a)) = finiteMean f := by
  have hsum : (∑ a : A, f (e a)) = ∑ b : B, f b := Fintype.sum_equiv e _ _ fun _ => rfl
  unfold finiteMean
  rw [hsum, Fintype.card_congr e]

/-- Under normalized counting on a nonempty product, evaluation has the uniform marginal. -/
private theorem finiteMean_eval {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype A] [DecidableEq A] (i : ι) (a : A) (f : A → ℝ) :
    finiteMean (fun z : ι → A => f (z i)) = finiteMean f := by
  letI : Nonempty (ι → A) := ⟨fun _ => a⟩
  let shift (b : A) : (ι → A) ≃ (ι → A) :=
    Equiv.piCongrRight (fun j : ι => if j = i then Equiv.swap a b else Equiv.refl A)
  refine finiteMean_of_relabel (fun z : ι → A => z i) a shift ?_ f
  intro b z
  change z i = a ↔ (if i = i then Equiv.swap a b else Equiv.refl A) (z i) = b
  rw [if_pos rfl, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

private theorem finiteMean_fin_lt {q s : ℕ} (hqs : q ≤ s) :
    finiteMean (fun b : Fin s => if b.val < q then (1 : ℝ) else 0) = (q : ℝ) / (s : ℝ) := by
  let e : Fin q ≃ {b : Fin s // b.val < q} :=
    { toFun := fun b => ⟨Fin.castLE hqs b, b.isLt⟩
      invFun := fun b => ⟨b.val.val, b.property⟩
      left_inv := fun b => Fin.ext rfl
      right_inv := fun b => Subtype.ext (Fin.ext rfl) }
  have hcount : (Finset.univ.filter (fun b : Fin s => b.val < q)).card = q := by
    rw [← Fintype.card_subtype (fun b : Fin s => b.val < q), ← Fintype.card_congr e,
      Fintype.card_fin]
  have hsum : (∑ b : Fin s, if b.val < q then (1 : ℝ) else 0) = (q : ℝ) := by
    calc
      _ = ∑ _b ∈ Finset.univ.filter (fun b : Fin s => b.val < q), (1 : ℝ) := by
        rw [Finset.sum_filter]
      _ = _ := by simp [hcount]
  unfold finiteMean
  rw [hsum, Fintype.card_fin]

/-- A hidden label has exact conditional success rate `q/s` at a smaller cutoff `q`. -/
theorem clockReveal_hidden_tick_mean {n m q s : ℕ} (x : Fin n → Fin m)
    (hs : 0 < s) (hsm : s ≤ m) (hqs : q ≤ s) (i : Fin n) (hi : (x i).val < s) :
    finiteMean (fun y : ClockRevealFiber x s => if (y.val i).val < q then (1 : ℝ) else 0) =
      (q : ℝ) / (s : ℝ) := by
  let e := clockRevealProductEquiv x hsm
  let j : ClockHiddenLabel x s := ⟨i, hi⟩
  have he (z : ClockHiddenLabel x s → Fin s) : (e.symm z).val i = Fin.castLE hsm (z j) := by
    change clockFillReveal x hsm z i = Fin.castLE hsm (z j)
    simp [clockFillReveal, hi, j]
  calc
    _ = finiteMean (fun z => if ((e.symm z).val i).val < q then (1 : ℝ) else 0) :=
      (finiteMean_comp_equiv e.symm (fun y : ClockRevealFiber x s =>
        if (y.val i).val < q then (1 : ℝ) else 0)).symm
    _ = finiteMean (fun z : ClockHiddenLabel x s → Fin s => if (z j).val < q then (1 : ℝ) else 0) := by
      simp only [he, Fin.coe_castLE]
    _ = finiteMean (fun b : Fin s => if b.val < q then (1 : ℝ) else 0) :=
      finiteMean_eval j ⟨0, hs⟩ (fun b : Fin s => if b.val < q then (1 : ℝ) else 0)
    _ = _ := finiteMean_fin_lt hqs

/-- Visible labels cannot contribute at a cutoff at most `s`; hidden labels contribute
with the same conditional probability `q/s`, for every nonempty reveal fiber. -/
theorem clockReveal_tick_mean {n m q s : ℕ} (x : Fin n → Fin m)
    (hs : 0 < s) (hsm : s ≤ m) (hqs : q ≤ s) (i : Fin n) :
    finiteMean (fun y : ClockRevealFiber x s => if (y.val i).val < q then (1 : ℝ) else 0) =
      ((q : ℝ) / (s : ℝ)) * (if (x i).val < s then (1 : ℝ) else 0) := by
  by_cases hi : (x i).val < s
  · simpa [hi] using clockReveal_hidden_tick_mean x hs hsm hqs i hi
  · have hh (y : ClockRevealFiber x s) : ¬ (y.val i).val < q := by
      have he := (clockReveal_eq_iff s x y.val).mp y.property i
      simp only [if_neg hi] at he
      rw [he]
      exact fun hy => hi (hy.trans_le hqs)
    simp [finiteMean, hh, hi]

private theorem finiteMean_sum {A ι : Type*} [Fintype A] [Fintype ι] (f : ι → A → ℝ) :
    finiteMean (fun a => ∑ i, f i a) = ∑ i, finiteMean (f i) := by
  unfold finiteMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem finiteMean_mul_left {A : Type*} [Fintype A] (w : ℝ) (f : A → ℝ) :
    finiteMean (fun a => w * f a) = w * finiteMean f := by
  unfold finiteMean
  rw [← Finset.mul_sum, mul_div_assoc]

/-- `Y_s` for arbitrary fixed real weights on the labeled ticks. -/
def clockWeightedPrefix {n m : ℕ} (w : Fin n → ℝ) (x : Fin n → Fin m) (s : ℕ) : ℝ :=
  ∑ i, w i * (if (x i).val < s then 1 else 0)

/-- Exact finite reverse conditional mean on each reveal fiber. Uniform counting here is
conditional counting for the full product clock, with no conditioning on BF or on ties. -/
theorem clockReveal_weighted_mean {n m q s : ℕ} (w : Fin n → ℝ) (x : Fin n → Fin m)
    (hs : 0 < s) (hsm : s ≤ m) (hqs : q ≤ s) :
    finiteMean (fun y : ClockRevealFiber x s => clockWeightedPrefix w y.val q) =
      ((q : ℝ) / (s : ℝ)) * clockWeightedPrefix w x s := by
  unfold clockWeightedPrefix
  rw [finiteMean_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [finiteMean_mul_left, clockReveal_tick_mean x hs hsm hqs i, mul_left_comm (w i)]

end

end BFAbsolute.Rank78
