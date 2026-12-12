import BFAbsolute.Rank78.Base
import BFAbsolute.Rank78.RowVolume

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Prefix

noncomputable section

/-- A row's labels remain distinct. The only added coordinates are four
fill positions and the one possible residual debit on each row. -/
abbrev RowLabel {I : Instance} (f : Label I → Fin (opt I)) (j : Fin (opt I)) := {a : Label I // f a = j}

abbrev AugLabel {I : Instance} (f : Label I → Fin (opt I)) := Σ j : Fin (opt I), Option (RowLabel f j ⊕ Fin 4)

def realLift {I : Instance} (f : Label I → Fin (opt I)) (i : Label I) : AugLabel f :=
  ⟨f i, some (.inl ⟨i,rfl⟩)⟩

theorem realLift_injective {I : Instance} (f : Label I → Fin (opt I)) : Function.Injective (realLift f) := by
  let π : AugLabel f → Option (Label I) := fun y => match y.2 with
    | some (.inl a) => some a.val
    | _ => none
  intro a b h
  exact Option.some.inj (congrArg π h)

theorem sum_rowLabel {I : Instance} (f : Label I → Fin (opt I)) (j : Fin (opt I)) (a : Label I → ℝ) :
    (∑ i : RowLabel f j, a i.val) = ∑ i : Label I with f i = j, a i :=
  (Finset.sum_subtype _ (by simp) a).symm

theorem sum_rowLabel_nat {I : Instance} (f : Label I → Fin (opt I)) (j : Fin (opt I)) (a : Label I → ℕ) :
    (∑ i : RowLabel f j, a i.val) = ∑ i : Label I with f i = j, a i :=
  (Finset.sum_subtype _ (by simp) a).symm

def rowMissing {I : Instance} (f : Label I → Fin (opt I)) (j : Fin (opt I)) : ℕ :=
  3 - ∑ a : RowLabel f j, units I a.val

def extraRaw (I : Instance) (extra : Label I → ℝ) (a : Label I) : ℝ :=
  8 * I.size a - 3 * units I a + extra a

def augWeights (I : Instance) (f : Label I → Fin (opt I)) (extra : Label I → ℝ)
    (retain : Fin (opt I) → ℕ) (i : AugLabel f) : ℝ :=
  rowWeight (fun a : RowLabel f i.1 => extraRaw I extra a.val) (rowLoad I f i.1)
    (rowMissing f i.1) (retain i.1) i.2

theorem rowMissing_add_units (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) (j : Fin (opt I)) :
    (∑ i : RowLabel f j, units I i.val) + rowMissing f j = 3 := by
  unfold rowMissing
  apply Nat.add_sub_of_le
  rw [sum_rowLabel_nat]
  exact BFAbsolute.Cut.row_units_le_three _ I.size _ le_rfl (fun a _ => I.size_pos a) (hf j)

theorem sum_rowMissing (I : Instance) (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1) :
    ∑ j, rowMissing f j = D I := by
  have hs : (∑ j, ((∑ a : RowLabel f j, units I a.val) + rowMissing f j)) = ∑ _ : Fin (opt I), 3 :=
    Finset.sum_congr rfl (fun j _ => rowMissing_add_units I f hf j)
  have hthree : (∑ _ : Fin (opt I), (3 : ℕ)) = 3 * opt I := by simp [Nat.mul_comm]
  rw [hthree, Finset.sum_add_distrib] at hs
  simp only [sum_rowLabel_nat f, Finset.sum_fiberwise] at hs
  have h := sum_units_add_D I
  omega

theorem rowLoad_nonneg' (I : Instance) (f : Label I → Fin (opt I)) (j : Fin (opt I)) :
    0 ≤ rowLoad I f j := by
  unfold rowLoad
  exact Finset.sum_nonneg (fun a _ => (I.size_pos a).le)

theorem sum_extraRaw_row (I : Instance) (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1)
    (extra : Label I → ℝ) (j : Fin (opt I)) :
    (∑ i : RowLabel f j, extraRaw I extra i.val) =
    8*rowLoad I f j-9+3*(rowMissing f j : ℝ) + ∑ i : RowLabel f j, extra i.val := by
  have hp₀ := rowMissing_add_units I f hf j
  have hp : ((∑ i : RowLabel f j, units I i.val : ℕ) : ℝ) + rowMissing f j = 3 := by
    rw [← Nat.cast_add, hp₀]
    norm_num
  unfold extraRaw
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum]
  rw [sum_rowLabel f j I.size]
  change _ = 8*(∑ a : Label I with f a = j, I.size a)-9+_+_
  linarith only [hp]

theorem augWeights_real_le (I : Instance) (f : Label I → Fin (opt I)) (extra : Label I → ℝ)
    (retain : Fin (opt I) → ℕ) (hr : ∀ j, retain j ≤ rowMissing f j) (i : Label I) :
    augWeights I f extra retain (realLift f i) ≤ extraRaw I extra i :=
  rowWeight_le_raw _ _ _ _ (by exact_mod_cast hr (f i)) _

/-- Global prefix domination holds for *any* choice of coordinates, in
particular simultaneously at all through-tick cutoffs. The row packing and
all vector coordinates are fixed before the clock is sampled. -/
theorem augWeights_prefix (I : Instance) (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1)
    (extra : Label I → ℝ) (retain : Fin (opt I) → ℕ) (hr : ∀ j, retain j ≤ rowMissing f j)
    (sel : AugLabel f → Bool) :
    (∑ a : Label I, if sel (realLift f a) then extraRaw I extra a else 0) - 3*D I ≤
      (∑ i : AugLabel f, if sel i then augWeights I f extra retain i else 0)-3*(∑ j, (retain j : ℝ)) := by
  let F (a : Label I) := if sel (realLift f a) then extraRaw I extra a else 0
  have hl (j : Fin (opt I)) :
      (∑ a : Label I with f a = j, F a) ≤
      (∑ y : Option (RowLabel f j ⊕ Fin 4), if sel ⟨j,y⟩ then augWeights I f extra retain ⟨j,y⟩ else 0) +
        3*((rowMissing f j : ℝ)-retain j) := by
    rw [← sum_rowLabel f j F]
    have h := rowWeight_prefix (fun a : RowLabel f j => extraRaw I extra a.val) (hf j)
      (by exact_mod_cast hr j : (retain j : ℝ) ≤ rowMissing f j) (fun y => sel ⟨j,y⟩)
    refine le_trans ?_ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro a _
    cases a with
    | mk a h =>
      dsimp only [F, realLift]
      cases h
      rfl
  have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin (opt I)))) => hl j
  rw [Finset.sum_fiberwise, Finset.sum_add_distrib] at h
  let G (a : AugLabel f) : ℝ := if sel a then augWeights I f extra retain a else 0
  change _ ≤ (∑ j, ∑ y, G ⟨j,y⟩) + _ at h
  rw [← Fintype.sum_sigma G, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum,
    sum_rowMissing I f hf] at h
  change (∑ a, F a) - 3 * D I ≤ (∑ a, G a) - 3 * ∑ j, (retain j : ℝ)
  linarith only [h]

/-- Fixed per-row budgets produce global caps. With no retained deficit this
is the fee support bound; with all fees zero it supplies the retained-price
profile used for early peaks. -/
theorem augWeights_profile (I : Instance) (f : Label I → Fin (opt I)) (hf : ∀ j, rowLoad I f j ≤ 1)
    (extra : Label I → ℝ) (retain : Fin (opt I) → ℕ) (hr : ∀ j, retain j ≤ rowMissing f j)
    (hextra : ∀ a, 0 ≤ extra a) (hraw : ∀ a, -2 ≤ extraRaw I extra a ∧ extraRaw I extra a ≤ 2)
    (hneg : ∀ j, (∑ a : RowLabel f j, Prefix.negPart (extraRaw I extra a.val)) +
      (∑ a : RowLabel f j, extra a.val) ≤ 3 - (retain j : ℝ)) :
    let w := augWeights I f extra retain
    (∀ a, -2 ≤ w a ∧ w a ≤ 2) ∧
    (∑ a, w a) = -(opt I : ℝ) + 3*(∑ j, (retain j : ℝ)) + ∑ a : Label I, extra a ∧
    (∑ a, Prefix.posPart (w a)) ≤ 2*(opt I : ℝ) + 2*(∑ j, (retain j : ℝ)) := by
  intro w
  let E (j : Fin (opt I)) := ∑ a : RowLabel f j, extra a.val
  have hh (j : Fin (opt I)) := rowWeight_profile (fun a : RowLabel f j => extraRaw I extra a.val)
    (rowLoad I f j) (rowMissing f j) (retain j) (E j)
    ⟨rowLoad_nonneg' I f j,hf j⟩ ⟨Nat.cast_nonneg _,by exact_mod_cast hr j⟩
    (Finset.sum_nonneg fun a _ => hextra a.val) (sum_extraRaw_row I f hf extra j) (fun a => hraw a.val)
  have hE : (∑ j, E j) = ∑ a : Label I, extra a := by
    simp only [E, sum_rowLabel f, Finset.sum_fiberwise]
  refine ⟨fun a => (hh a.1).1 a.2, ?_, ?_⟩
  · rw [Fintype.sum_sigma]
    change (∑ j, ∑ a : Option (RowLabel f j ⊕ Fin 4), w ⟨j,a⟩) = _
    have he : (∑ j, ∑ a : Option (RowLabel f j ⊕ Fin 4), w ⟨j,a⟩) =
        ∑ j, (-1 + 3*(retain j : ℝ) + E j) := Finset.sum_congr rfl fun j _ => (hh j).2.1
    rw [he, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hE]
    simp [nsmul_eq_mul]
  · rw [Fintype.sum_sigma]
    have ht (j : Fin (opt I)) : (∑ a : Option (RowLabel f j ⊕ Fin 4), Prefix.posPart (w ⟨j,a⟩)) ≤
        2 + 2 * (retain j : ℝ) := by
      have he := (hh j).2.2
      change (∑ a, Prefix.posPart (w ⟨j,a⟩)) = _ at he
      rw [he]
      apply max_le
      · have hs : (∑ a : RowLabel f j, Prefix.negPart (extraRaw I extra a.val)) + E j ≤ 3 - (retain j : ℝ) := hneg j
        linarith only [hs]
      · have hn : (0 : ℝ) ≤ retain j := Nat.cast_nonneg _
        linarith only [hn]
    refine (Finset.sum_le_sum (fun j _ => ht j)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul, mul_comm]

end

end BFAbsolute.Rank78
