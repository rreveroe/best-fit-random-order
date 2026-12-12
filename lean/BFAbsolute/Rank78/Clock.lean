import BFShared.Mean
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite clock retains product sampling, with a separate priority permutation for ties. -/

namespace BFAbsolute.Rank78

noncomputable section

/-- The normalized counting mean on a finite type. -/
def finiteMean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card Ω : ℝ)

/-- Relabeling the sample space transports the reference fiber to any other fiber. -/
def fiberEquivOfRelabel {Ω β : Type*} (p : Ω → β) (b₀ : β)
    (shift : β → Ω ≃ Ω) (h : ∀ b x, p x = b₀ ↔ p (shift b x) = b) (b : β) :
    {x // p x = b₀} ≃ {x // p x = b} :=
  (shift b).subtypeEquiv (h b)

/-- An equivariant finite statistic with transport from one reference fiber to all fibers
has the uniform output mean. No conditioning on a good event is used. -/
theorem finiteMean_of_relabel {Ω β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype β]
    (p : Ω → β) (b₀ : β) (shift : β → Ω ≃ Ω)
    (h : ∀ b x, p x = b₀ ↔ p (shift b x) = b) (f : β → ℝ) :
    finiteMean (fun x => f (p x)) = finiteMean f := by
  classical
  let F := {x // p x = b₀}
  let e : Ω ≃ β × F := (Equiv.sigmaFiberEquiv p).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun b => (fiberEquivOfRelabel p b₀ shift h b).symm)
  have hsum : (∑ x : Ω, f (p x)) = ∑ z : β × F, f z.1 := by
    apply Fintype.sum_equiv e
    intro x
    rfl
  have hcard : Fintype.card Ω = Fintype.card β * Fintype.card F :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  letI : Nonempty F := ⟨(e (Classical.choice ‹Nonempty Ω›)).2⟩
  have hF : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  unfold finiteMean
  rw [hsum, hcard, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm (Fintype.card F : ℝ), mul_div_mul_right _ _ hF]

/-- A uniform sample on this product assigns independent uniform ticks to labels, and
an independent uniform permutation giving each label its priority. -/
abbrev ClockSample (n m : ℕ) := (Fin n → Fin m) × Equiv.Perm (Fin n)

theorem clockSample_card (n m : ℕ) : Fintype.card (ClockSample n m) = m ^ n * n.factorial := by
  simp only [ClockSample, Fintype.card_prod, Fintype.card_pi_const, Fintype.card_perm,
    Fintype.card_fin]

/-- Rank `j` represents the right endpoint `(j+1)/m`, not `j/m`. -/
def clockTime {m : ℕ} (j : Fin m) : ℝ := ((j.val : ℝ) + 1) / (m : ℝ)

/-- The prefix at the exact cutoff `s/m` includes precisely the first `s` ticks. -/
theorem clockTime_le_cutoff {m : ℕ} (hm : 0 < m) (j : Fin m) (s : ℕ) :
    clockTime j ≤ (s : ℝ) / (m : ℝ) ↔ j.val < s := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [clockTime, div_le_div_iff_of_pos_right hm', ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] <;>
    omega

/-- The exact window `(a/m,s/m]` includes ranks from `a` through `s-1`. -/
theorem clockTime_in_window {m : ℕ} (hm : 0 < m) (j : Fin m) (a s : ℕ) :
    ((a : ℝ) / (m : ℝ) < clockTime j ∧ clockTime j ≤ (s : ℝ) / (m : ℝ)) ↔
      a ≤ j.val ∧ j.val < s := by
  have ha : (a : ℝ) / (m : ℝ) < clockTime j ↔ a ≤ j.val := by
    rw [← not_le, clockTime_le_cutoff hm, not_lt]
  rw [ha, clockTime_le_cutoff hm]

/-- The priority coordinate makes the lexicographic key injective, even at tied ticks. -/
def clockKey {n m : ℕ} (x : ClockSample n m) (i : Fin n) : Fin m ×ₗ Fin n :=
  toLex (x.1 i, x.2 i)

theorem clockKey_injective {n m : ℕ} (x : ClockSample n m) :
    Function.Injective (clockKey x) := by
  intro i j h
  exact x.2.injective (congrArg (fun z : Fin m ×ₗ Fin n => (ofLex z).2) h)

/-- From position to label: sort by tick, then by the independent priority. -/
def clockOrder {n m : ℕ} (x : ClockSample n m) : Equiv.Perm (Fin n) :=
  Tuple.sort (clockKey x)

theorem clockOrder_monotone {n m : ℕ} (x : ClockSample n m) :
    Monotone (clockKey x ∘ clockOrder x) :=
  Tuple.monotone_sort _

/-- Move both attributes of old label `i` to new label `τ i`. -/
def clockRelabel {n m : ℕ} (τ : Equiv.Perm (Fin n)) : ClockSample n m ≃ ClockSample n m :=
  (τ.arrowCongr (Equiv.refl (Fin m))).prodCongr (τ.equivCongr (Equiv.refl (Fin n)))

theorem clockOrder_relabel {n m : ℕ} (τ : Equiv.Perm (Fin n)) (x : ClockSample n m) :
    clockOrder (clockRelabel τ x) = (clockOrder x).trans τ := by
  have hkey : clockKey (clockRelabel τ x) = clockKey x ∘ τ.symm := rfl
  have hsort := Tuple.comp_perm_comp_sort_eq_comp_sort (f := clockKey x) (σ := τ.symm)
  rw [← hkey] at hsort
  apply Equiv.ext
  intro i
  have hi : τ.symm (clockOrder (clockRelabel τ x) i) = clockOrder x i :=
    clockKey_injective x (congrFun hsort i)
  exact (τ.apply_symm_apply _).symm.trans (congrArg τ hi)

private theorem clockOrder_fiber_iff {n m : ℕ} (π : Equiv.Perm (Fin n))
    (x : ClockSample n m) :
    clockOrder x = Equiv.refl (Fin n) ↔ clockOrder (clockRelabel π x) = π := by
  rw [clockOrder_relabel]
  constructor
  · intro h
    rw [h, Equiv.refl_trans]
  · intro h
    apply Equiv.ext
    intro i
    exact π.injective (congrArg (fun e : Equiv.Perm (Fin n) => e i) h)

/-- Every pair of labeled orders has equinumerous fibers (also at finite mesh). -/
def clockOrderFiberEquiv {n m : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    {x : ClockSample n m // clockOrder x = π} ≃ {x : ClockSample n m // clockOrder x = ρ} :=
  (fiberEquivOfRelabel clockOrder (Equiv.refl (Fin n)) clockRelabel clockOrder_fiber_iff π).symm.trans
    (fiberEquivOfRelabel clockOrder (Equiv.refl (Fin n)) clockRelabel clockOrder_fiber_iff ρ)

private theorem clockSample_nonempty (n m : ℕ) (hm : 0 < m) : Nonempty (ClockSample n m) :=
  ⟨(fun _ => ⟨0, hm⟩, Equiv.refl (Fin n))⟩

/-- Exact uniform law on labeled orders, including outcomes with arbitrary ties. -/
theorem clockOrder_mean {n m : ℕ} (hm : 0 < m) (f : Equiv.Perm (Fin n) → ℝ) :
    finiteMean (fun x : ClockSample n m => f (clockOrder x)) = finiteMean f := by
  letI : Nonempty (ClockSample n m) := clockSample_nonempty n m hm
  exact finiteMean_of_relabel clockOrder (Equiv.refl (Fin n)) clockRelabel clockOrder_fiber_iff f

/-- Exact agreement with the order average used by the shared Best Fit model. -/
theorem clockOrder_permMean (I : BFShared.Instance) {m : ℕ} (hm : 0 < m)
    (f : BFShared.Order I → ℝ) :
    finiteMean (fun x : ClockSample I.n m => f (clockOrder x)) = BFShared.permMean I f :=
  clockOrder_mean hm f

/-- Apply a tick permutation at just coordinate `j`. The choice may depend on other ticks,
but must be unchanged by updates at `j`. -/
private def changeTick {n m : ℕ} (j : Fin n) (σ : (Fin n → Fin m) → Equiv.Perm (Fin m))
    (hσ : ∀ t v, σ (Function.update t j v) = σ t) : ClockSample n m ≃ ClockSample n m where
  toFun x := (Function.update x.1 j (σ x.1 (x.1 j)), x.2)
  invFun x := (Function.update x.1 j ((σ x.1).symm (x.1 j)), x.2)
  left_inv x := by
    refine Prod.ext ?_ rfl
    dsimp
    rw [hσ, Function.update_self, Equiv.symm_apply_apply, Function.update_idem,
      Function.update_eq_self]
  right_inv x := by
    refine Prod.ext ?_ rfl
    dsimp
    rw [hσ, Function.update_self, Equiv.apply_symm_apply, Function.update_idem,
      Function.update_eq_self]

/-- Each tick has the exact uniform marginal on the full sample space. -/
theorem clockTick_mean {n m : ℕ} (hm : 0 < m) (j : Fin n) (f : Fin m → ℝ) :
    finiteMean (fun x : ClockSample n m => f (x.1 j)) = finiteMean f := by
  letI : Nonempty (ClockSample n m) := clockSample_nonempty n m hm
  let a : Fin m := ⟨0, hm⟩
  let shift (b : Fin m) := changeTick j (fun _ => Equiv.swap a b) (fun _ _ => rfl)
  refine finiteMean_of_relabel (fun x : ClockSample n m => x.1 j) a shift ?_ f
  intro b x
  change x.1 j = a ↔ Function.update x.1 j (Equiv.swap a b (x.1 j)) j = b
  rw [Function.update_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- On the no-tie event, the entire through-tick prefix at an arrival is
exactly the actual through-arrival prefix. Sorting itself is defined even
on bad outcomes. -/
theorem clock_prefix_iff_of_injective {n m : ℕ} (x : ClockSample n m)
    (h : Function.Injective x.1) (i j : Fin n) :
    x.1 (clockOrder x i) ≤ x.1 (clockOrder x j) ↔ i ≤ j := by
  have hmono : Monotone (fun i : Fin n => x.1 (clockOrder x i)) := by
    intro a b hab
    exact Prod.Lex.monotone_fst _ _ (clockOrder_monotone x hab)
  refine ⟨?_, fun hij => hmono hij⟩
  intro he
  apply le_of_not_gt
  intro hij
  have hs := hmono hij.le
  have hj := (clockOrder x).injective (h (le_antisymm hs he))
  exact hij.ne hj

/-- Two distinct labels tie with probability exactly `1/m`. -/
theorem clockTie_mean {n m : ℕ} (hm : 0 < m) (i j : Fin n) (hij : i ≠ j) :
    finiteMean (fun x : ClockSample n m => if x.1 i = x.1 j then (1 : ℝ) else 0) =
      1 / (m : ℝ) := by
  classical
  let a : Fin m := ⟨0, hm⟩
  let e := changeTick j (fun t => Equiv.swap (t i) a)
    (fun t v => by
      change Equiv.swap (Function.update t j v i) a = Equiv.swap (t i) a
      rw [Function.update_of_ne hij])
  have hsum : (∑ x : ClockSample n m, if x.1 i = x.1 j then (1 : ℝ) else 0) =
      ∑ x : ClockSample n m, if x.1 j = a then (1 : ℝ) else 0 := by
    apply Fintype.sum_equiv e
    intro x
    have h : (e x).1 j = a ↔ x.1 j = x.1 i := by
      change Function.update x.1 j (Equiv.swap (x.1 i) a (x.1 j)) j = a ↔ _
      rw [Function.update_self, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    by_cases he : x.1 i = x.1 j
    · rw [if_pos he, if_pos (h.mpr he.symm)]
    · rw [if_neg he, if_neg (fun hh => he (h.mp hh).symm)]
  calc
    _ = finiteMean (fun x : ClockSample n m => if x.1 j = a then (1 : ℝ) else 0) := by
      unfold finiteMean
      rw [hsum]
    _ = finiteMean (fun b : Fin m => if b = a then (1 : ℝ) else 0) :=
      clockTick_mean hm j (fun b : Fin m => if b = a then (1 : ℝ) else 0)
    _ = _ := by simp [finiteMean, Fintype.sum_ite_eq']

/-- The increasing pairs enumerate each potential collision once. -/
def clockPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

/-- The union-bound numerator is the number of increasing label pairs. -/
theorem clockCollision_le {n m : ℕ} (hm : 0 < m) :
    finiteMean (fun x : ClockSample n m =>
      if ∃ i j, i < j ∧ x.1 i = x.1 j then (1 : ℝ) else 0) ≤
      ((clockPairs n).card : ℝ) / (m : ℝ) := by
  classical
  let g (p : Fin n × Fin n) (x : ClockSample n m) : ℝ :=
    if x.1 p.1 = x.1 p.2 then 1 else 0
  have hg (p : Fin n × Fin n) (x : ClockSample n m) : 0 ≤ g p x := by
    by_cases h : x.1 p.1 = x.1 p.2 <;> simp [g, h]
  have hpoint (x : ClockSample n m) :
      (if ∃ i j, i < j ∧ x.1 i = x.1 j then (1 : ℝ) else 0) ≤ ∑ p ∈ clockPairs n, g p x := by
    by_cases h : ∃ i j, i < j ∧ x.1 i = x.1 j
    · rw [if_pos h]
      obtain ⟨i, j, hij, he⟩ := h
      have hmem : (i, j) ∈ clockPairs n := by simp [clockPairs, hij]
      calc
        (1 : ℝ) = g (i, j) x := by simp [g, he]
        _ ≤ _ := Finset.single_le_sum (fun p _ => hg p x) hmem
    · rw [if_neg h]
      exact Finset.sum_nonneg fun p _ => hg p x
  calc
    _ ≤ finiteMean (fun x : ClockSample n m => ∑ p ∈ clockPairs n, g p x) := by
      unfold finiteMean
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpoint x)
      exact Nat.cast_nonneg _
    _ = ∑ p ∈ clockPairs n, finiteMean (g p) := by
      unfold finiteMean
      rw [Finset.sum_comm, Finset.sum_div]
    _ = _ := by
      calc
        _ = ∑ _p ∈ clockPairs n, 1 / (m : ℝ) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hp' : p.1 < p.2 := by simpa [clockPairs] using hp
          exact clockTie_mean hm p.1 p.2 (ne_of_lt hp')
        _ = _ := by simp [div_eq_mul_inv]

end

end BFAbsolute.Rank78
