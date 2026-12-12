import BFAbsolute.Rank78.Base

/-! Offline row counts for the two fee modes above a third. -/

namespace BFAbsolute.Rank78

open BFShared BFAbsolute.Cut
open scoped BigOperators

noncomputable section

/-- Large labels whose size clears the core threshold for `x`. -/
def feeLarge (I : Instance) (x : ℝ) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter fun a => 1 / 2 < I.size a ∧ 1 - x < I.size a

/-- Marked labels strictly below `x`. -/
def feeWeak (I : Instance) (x : ℝ) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter fun a => (1 / 4 < I.size a ∧ I.size a ≤ 1 / 2) ∧ I.size a < x

/-- Marked labels at or above `x`, including ties. -/
def feeNonweak (I : Instance) (x : ℝ) (S : Finset (Label I)) : Finset (Label I) :=
  S.filter fun a => (1 / 4 < I.size a ∧ I.size a ≤ 1 / 2) ∧ x ≤ I.size a

def feeRowDeficit (I : Instance) (S : Finset (Label I)) : ℕ :=
  3 - ∑ a ∈ S, units I a

private theorem row_card_volume {I : Instance} {S T : Finset (Label I)} {y : ℝ}
    (hcap : (∑ a ∈ S, I.size a) ≤ 1) (hsub : T ⊆ S) (hT : T.Nonempty)
    (hy : ∀ a ∈ T, y < I.size a) : (T.card : ℝ) * y < 1 := by
  obtain ⟨a, ha⟩ := hT
  have hsum := Finset.sum_lt_sum (s := T) (fun a ha => (hy a ha).le) ⟨a, ha, hy a ha⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
    (fun a _ _ => (I.size_pos a).le)
  have hlt := hsum.trans_le (hle.trans hcap)
  simpa [nsmul_eq_mul] using hlt

/-- A feasible row pays for each large core using a weak mark or a missing unit.
Beyond the first nonweak mark, a row must also pay in weak marks or missing units. -/
theorem fee_row_counts {I : Instance} {x : ℝ} (hx : 1 / 3 < x)
    (S : Finset (Label I)) (hcap : (∑ a ∈ S, I.size a) ≤ 1) :
    (feeLarge I x S).card ≤ (feeWeak I x S).card + feeRowDeficit I S ∧
    (feeNonweak I x S).card ≤ 1 + (feeWeak I x S).card + feeRowDeficit I S := by
  classical
  let B := feeLarge I x S
  let W := feeWeak I x S
  let N := feeNonweak I x S
  let d := feeRowDeficit I S
  change B.card ≤ W.card + d ∧ N.card ≤ 1 + W.card + d
  have hB (a : Label I) (ha : a ∈ B) : a ∈ S ∧ (1 / 2 < I.size a ∧ 1 - x < I.size a) :=
    Finset.mem_filter.mp ha
  have hN (a : Label I) (ha : a ∈ N) : a ∈ S ∧ (IsMarked (I.size a) ∧ x ≤ I.size a) :=
    Finset.mem_filter.mp ha
  have hBone : B.card ≤ 1 := by
    by_contra! h
    have htwo : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast (show 2 ≤ B.card by omega)
    have hvol := row_card_volume hcap (fun a ha => (hB a ha).1)
      (Finset.card_pos.mp (show 0 < B.card by omega)) (fun a ha => (hB a ha).2.1)
    linarith only [htwo, hvol]
  have hNtwo : N.card ≤ 2 := by
    by_contra! h
    have hthree : (3 : ℝ) ≤ (N.card : ℝ) := by exact_mod_cast (show 3 ≤ N.card by omega)
    have hvol := row_card_volume hcap (fun a ha => (hN a ha).1)
      (Finset.card_pos.mp (show 0 < N.card by omega)) (fun a ha => hx.trans_le (hN a ha).2.2)
    linarith only [hthree, hvol]
  by_cases hpay : 0 < W.card + d
  · exact ⟨by omega, by omega⟩
  have hWzero : W.card = 0 := by omega
  have hd : d = 0 := by omega
  have hbill : (∑ a ∈ S, units I a) ≤ 3 :=
    row_units_le_three S I.size (1 / 4) le_rfl (fun a _ => I.size_pos a) hcap
  have hfull : (∑ a ∈ S, units I a) = 3 := by
    change 3 - (∑ a ∈ S, units I a) = 0 at hd
    omega
  let L := S.filter fun a => 1 / 2 < I.size a
  let M := S.filter fun a => 1 / 4 < I.size a ∧ I.size a ≤ 1 / 2
  have hM (a : Label I) (ha : a ∈ M) : a ∈ S ∧ IsMarked (I.size a) := Finset.mem_filter.mp ha
  have hMN : M ⊆ N := by
    intro a ha
    obtain ⟨haS, haM⟩ := hM a ha
    have hax : x ≤ I.size a := by
      apply le_of_not_gt
      intro hn
      have hw : a ∈ W := Finset.mem_filter.mpr ⟨haS, haM, hn⟩
      rw [Finset.card_eq_zero.mp hWzero] at hw
      simpa using hw
    exact Finset.mem_filter.mpr ⟨haS, haM, hax⟩
  have hNM : N ⊆ M := fun a ha => Finset.mem_filter.mpr ⟨(hN a ha).1, (hN a ha).2.1⟩
  have htypes : (L.card = 1 ∧ M.card = 1) ∨ (L.card = 0 ∧ M.card = 3) :=
    full_row_types S I.size (1 / 4) (by norm_num) hfull
  rcases htypes with ⟨_, hm⟩ | ⟨_, hm⟩
  · have hBzero : B.card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨m, hmM⟩ := Finset.card_pos.mp (show 0 < M.card by omega)
      obtain ⟨haS, haBig, haX⟩ := hB a ha
      obtain ⟨hmS, hmMarked⟩ := hM m hmM
      have hmX := (hN m (hMN hmM)).2.2
      have hne : a ≠ m := by
        intro he
        rw [he] at haBig
        exact (not_lt_of_ge hmMarked.2) haBig
      have hsub : ({a, m} : Finset (Label I)) ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨haS, Finset.singleton_subset_iff.mpr hmS⟩
      have hvol := Finset.sum_le_sum_of_subset_of_nonneg (f := I.size) hsub
        (fun i _ _ => (I.size_pos i).le)
      rw [Finset.sum_pair hne] at hvol
      linarith only [hvol, hcap, haX, hmX]
    have hN1 := Finset.card_le_card hNM
    exact ⟨by omega, by omega⟩
  · have hM2 := Finset.card_le_card hMN
    omega

private theorem sum_row_filter {I : Instance} {k : ℕ} (f : Label I → Fin k)
    (p : Label I → Prop) [DecidablePred p] :
    (∑ j : Fin k, ((Finset.univ.filter fun a => f a = j).filter p).card) =
      (Finset.univ.filter p).card := by
  have hswap (j : Fin k) : ((Finset.univ.filter fun a => f a = j).filter p) =
      (Finset.univ.filter p).filter (fun a => f a = j) := by
    ext a
    simp [and_comm]
  simp only [hswap]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private theorem sum_fee_row_deficit (I : Instance) (f : Label I → Fin (opt I))
    (hf : ∀ j, rowLoad I f j ≤ 1) :
    (∑ j : Fin (opt I), feeRowDeficit I (Finset.univ.filter fun a => f a = j)) = D I := by
  let S (j : Fin (opt I)) := Finset.univ.filter fun a => f a = j
  change (∑ j, feeRowDeficit I (S j)) = D I
  have hrow (j : Fin (opt I)) : feeRowDeficit I (S j) + (∑ a ∈ S j, units I a) = 3 :=
    Nat.sub_add_cancel (row_units_le_three (S j) I.size (1 / 4) le_rfl
      (fun a _ => I.size_pos a) (hf j))
  have hsum : (∑ j, (feeRowDeficit I (S j) + (∑ a ∈ S j, units I a))) = ∑ _j : Fin (opt I), 3 :=
    Finset.sum_congr rfl (fun j _ => hrow j)
  have hpart : (∑ j, ∑ a ∈ S j, units I a) = ∑ a : Label I, units I a :=
    Finset.sum_fiberwise Finset.univ f (units I)
  rw [Finset.sum_add_distrib, hpart] at hsum
  have htotal : (∑ j, feeRowDeficit I (S j)) + (∑ a : Label I, units I a) = 3 * opt I := by
    simpa [Nat.mul_comm] using hsum
  have hD := sum_units_add_D I
  omega

/-- Sum the row bounds for modes above a third over any optimal assignment. -/
theorem optimal_fee_counts (I : Instance) {x : ℝ} (hx : 1 / 3 < x) :
    (feeLarge I x Finset.univ).card ≤ (feeWeak I x Finset.univ).card + D I ∧
    (feeNonweak I x Finset.univ).card ≤ opt I + (feeWeak I x Finset.univ).card + D I := by
  obtain ⟨f, hf⟩ := (opt_spec I).2.1
  have hrow (j : Fin (opt I)) := fee_row_counts hx (Finset.univ.filter fun a => f a = j) (hf j)
  have hL := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (opt I)))) (fun j _ => (hrow j).1)
  have hN := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (opt I)))) (fun j _ => (hrow j).2)
  have hD := sum_fee_row_deficit I f hf
  constructor
  · simpa only [feeLarge, feeWeak, Finset.sum_add_distrib, sum_row_filter, hD] using hL
  · simp only [feeNonweak, feeWeak, Finset.sum_add_distrib, sum_row_filter, hD] at hN
    simpa [feeNonweak, feeWeak] using hN

end

end BFAbsolute.Rank78
