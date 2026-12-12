import BFAbsolute.Rank78.Gate

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

/-- Original integer price is partitioned into available price and one unit
per selected label, even when the selection is made after seeing the order. -/
theorem units_eq_net_add (I : Instance) {S : Finset (Label I)} (hS : MarkedSet I S) (a : Label I) :
    units I a = netUnits I S a + if a ∈ S then 1 else 0 := by
  by_cases ha : a ∈ S
  · simp [netUnits, ha, units_marked (hS a ha)]
  · simp [netUnits, ha]

def suffixUnits (I : Instance) (π : Order I) (S : Finset (Label I)) (t : ℕ) : ℕ :=
  ∑ j : Fin I.n with t ≤ j.val, netUnits I S (π j)

theorem prefix_suffix_units (I : Instance) (π : Order I) {S : Finset (Label I)}
    (hS : MarkedSet I S) (t : ℕ) :
    (∑ j ∈ positions I t, units I (π j)) + suffixUnits I π S t + S.card =
      3 * opt I - D I + (arrivals I π S t).card := by
  classical
  have hp : (∑ j ∈ positions I t, units I (π j)) =
      (∑ j ∈ positions I t, netUnits I S (π j)) + (arrivals I π S t).card := by
    simp only [units_eq_net_add I hS, Finset.sum_add_distrib, ← Finset.sum_filter,
      arrivals, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
  have hsum : (∑ j ∈ positions I t, netUnits I S (π j)) + suffixUnits I π S t =
      ∑ a : Label I, netUnits I S a := by
    simpa only [positions, suffixUnits, not_lt, Equiv.sum_comp] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin I.n => j.val < t)
        (fun j => netUnits I S (π j)))
  have htotal : (∑ a : Label I, units I a) = (∑ a : Label I, netUnits I S a) + S.card := by
    simp only [units_eq_net_add I hS, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
  have hk := sum_units_add_D I
  omega

theorem prefix_volume (I : Instance) (π : Order I) (t : ℕ) (ht : t ≤ I.n) :
    (stateAfter I π t).sum = ∑ j ∈ positions I t, I.size (π j) := by
  induction t with
  | zero => simp [positions, stateAfter, runFrom]
  | succ t ih =>
    let j : Fin I.n := ⟨t, by omega⟩
    change (stateAfter I π (j.val + 1)).sum = ∑ a ∈ positions I (j.val + 1), I.size (π a)
    rw [stateAfter_succ, sum_step, ih (by omega), positions_succ, Finset.sum_insert (by simp), add_comm]

/-- Exact cancellation of the available suffix price in six-box units. -/
theorem split_score (I : Instance) (π : Order I) {S : Finset (Label I)}
    (hS : MarkedSet I S) {t : ℕ} (ht : t ≤ I.n) :
    8 * (stateAfter I π t).sum + 3 * (suffixUnits I π S t : ℝ) + 3 * S.card - 9 * opt I =
      X I π t + 3 * (arrivals I π S t).card := by
  have hpart := prefix_suffix_units I π hS t
  have hD := sum_units_add_D I
  have he : (∑ j ∈ positions I t, units I (π j)) + suffixUnits I π S t + S.card + D I =
      3 * opt I + (arrivals I π S t).card := by omega
  have hreal : ((∑ j ∈ positions I t, units I (π j) : ℕ) : ℝ) + suffixUnits I π S t + S.card + D I =
      3 * (opt I : ℝ) + (arrivals I π S t).card := by exact_mod_cast he
  rw [prefix_volume I π t ht, X, prefixScore, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum]
  linarith only [hreal]

/-- The other-bin charge, before using the size of the cut label. -/
theorem old_bins_bound (I : Instance) (π : Order I) (j : Fin I.n) :
    let s := stateAfter I π (j.val + 1)
    6 * ((s.length : ℝ) - 1) ≤
      8 * (s.sum - s.get (cutTarget I π j)) + otherDeficit I π j := by
  classical
  let s := stateAfter I π (j.val + 1)
  let b := cutTarget I π j
  let E := Finset.univ.erase b
  change 6 * ((s.length : ℝ) - 1) ≤
    8 * (s.sum - s.get b) + ∑ a ∈ E, max 0 (6 - 8 * s.get a)
  have hc : (E.card : ℝ) = (s.length : ℝ) - 1 := by
    have hp : 1 ≤ s.length := Nat.succ_le_of_lt (Nat.zero_lt_of_lt b.isLt)
    have hE : E.card = s.length - 1 := by simp [E, Finset.card_erase_of_mem, s]
    rw [hE, Nat.cast_sub hp, Nat.cast_one]
  have he : (∑ a ∈ E, s.get a) + s.get b = s.sum := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ b), ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro n hn hm
      simp
  have hbound : ∑ a ∈ E, (6 : ℝ) ≤ ∑ a ∈ E, (8 * s.get a + max 0 (6 - 8 * s.get a)) :=
    Finset.sum_le_sum fun a _ => by linarith only [le_max_right 0 (6 - 8 * s.get a)]
  rw [Finset.sum_const, nsmul_eq_mul, hc, Finset.sum_add_distrib, ← Finset.mul_sum] at hbound
  linarith only [he, hbound]

theorem target_load_ge_size (I : Instance) (π : Order I) (j : Fin I.n) :
    I.size (π j) ≤ (stateAfter I π (j.val + 1)).get (cutTarget I π j) := by
  rw [← load_eq_get, show (cutTarget I π j).val = destAt I π j by rfl, load_succ, if_pos rfl]
  change I.size (π j) ≤ preLoad I π j + I.size (π j)
  apply le_add_of_nonneg_left
  cases h : target (stateAfter I π j.val) (I.size (π j)) with
  | none =>
    have hd : destAt I π j = (stateAfter I π j.val).length := by simp [destAt, h]
    rw [preLoad, hd, load_eq_zero_of_ge _ le_rfl]
  | some b =>
    have hd : destAt I π j = b.val := by simp [destAt, h]
    rw [preLoad, hd, load_eq_get _ b]
    exact ((prefix_invariant I π _).1 _ (List.get_mem _ _)).1.le

theorem otherDeficit_zero_of_ordinary (I : Instance) (π : Order I) (j : Fin I.n)
    (hl : preLoad I π j ≤ 1 / 2) (hsmall : I.size (π j) ≤ 1 / 4) : otherDeficit I π j = 0 := by
  classical
  unfold otherDeficit
  dsimp only
  apply Finset.sum_eq_zero
  intro i hi
  have hd : i.val ≠ destAt I π j := by
    intro he
    exact (Finset.mem_erase.mp hi).1 (Fin.ext he)
  let a : Fin (stateAfter I π j.val).length := ⟨i.val, old_index_of_ne_dest I π j i.val i.isLt hd⟩
  have hr := low_destination_rejected_elsewhere I π j hl a hd
  have he := load_succ I π j i.val
  rw [if_neg hd, add_zero, load_eq_get _ i, load_eq_get _ a] at he
  exact max_eq_left (by linarith only [hsmall, hr, he])

end

end BFAbsolute.Rank78
