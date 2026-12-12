import BFAbsolute.Rank78.CutAccount
import BFAbsolute.Rank78.FeeLocal
import BFAbsolute.Rank78.LastCut
import BFAbsolute.Rank78.Light

namespace BFAbsolute.Rank78

open BFShared Cut

noncomputable section

/-- Pay a prefix's light-bin shortfall with at most two exceptional bins and
pairwise disjoint core receipts. Only real receipts in the prefix are charged. -/
theorem sum_shortfall_le_prefix_fees (I : Instance) (π : Order I) {t : ℕ} {x : ℝ}
    (hx : IsMarked x) (B E : Finset ℕ) (hE : E ⊆ B) (hc : E.card ≤ 2)
    (hload : ∀ b ∈ E, 1 - x ≤ load (stateAfter I π t) b)
    (W : ℕ → Finset (Fin I.n))
    (hw : ∀ b ∈ B \ E, W b ⊆ receipts I π b t)
    (hpay : ∀ b ∈ B \ E,
      shortfall (load (stateAfter I π t) b) ≤ ∑ j ∈ W b, fee x (I.size (π j))) :
    (∑ b ∈ B, shortfall (load (stateAfter I π t) b)) ≤
      (∑ j ∈ positions I t, fee x (I.size (π j))) + 2 * cutWidth x := by
  classical
  let O := B \ E
  let P := O.biUnion W
  have hdis (b : ℕ) (hb : b ∈ O) (c : ℕ) (hcb : c ∈ O) (hbc : b ≠ c) : Disjoint (W b) (W c) := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have hd := (mem_receipts.mp (hw b hb hj)).2
    have hd' := (mem_receipts.mp (hw c hcb hk)).2
    exact hbc (hd.trans hd'.symm)
  have hsub : P ⊆ positions I t := by
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨b, hb, hjb⟩
    exact mem_positions.mpr (mem_receipts.mp (hw b hb hjb)).1
  have hfees : (∑ b ∈ O, ∑ j ∈ W b, fee x (I.size (π j))) ≤
      ∑ j ∈ positions I t, fee x (I.size (π j)) := by
    rw [← Finset.sum_biUnion hdis]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => fee_nonneg hx)
  have hnormal := (Finset.sum_le_sum hpay).trans hfees
  have he : (∑ b ∈ E, shortfall (load (stateAfter I π t) b)) ≤ 2 * cutWidth x := by
    calc
      _ ≤ ∑ b ∈ E, cutWidth x := Finset.sum_le_sum fun b hb => shortfall_le_width hx (hload b hb)
      _ = (E.card : ℝ) * cutWidth x := by simp [nsmul_eq_mul]
      _ ≤ 2 * cutWidth x := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
        (by unfold cutWidth; linarith only [hx.1])
  rw [← Finset.sum_sdiff hE]
  exact add_le_add hnormal he

/-- Charge at a fixed size `x` dominating the actual cut item. All geometric
crossings are tested at `1 - x`; no monotonicity of the fee in `x` is used. -/
theorem actual_other_fee_le_of_size_le (I : Instance) (π : Order I) (j : Fin I.n) {x : ℝ}
    (hx : IsMarked x) (hsize : I.size (π j) ≤ x) (hprimary : preLoad I π j ≤ 1 / 2) :
    otherDeficit I π j ≤ (∑ a ∈ positions I (j.val+1), fee x (I.size (π a))) + 2 * cutWidth x := by
  classical
  let t := j.val+1
  let s := stateAfter I π t
  let Q := 1-x
  let A := (Finset.univ.erase (cutTarget I π j)).map (⟨Fin.val, Fin.val_injective⟩ : Fin s.length ↪ ℕ)
  let B := A.filter fun b => load s b ≤ 3 / 4
  have ht : t ≤ I.n := j.isLt
  have hraw (b : ℕ) (hb : b ∈ A) : Q < load s b := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hb
    have hd : i.val ≠ destAt I π j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    let pre : Fin (stateAfter I π j.val).length :=
      ⟨i.val, old_index_of_ne_dest I π j i.val i.isLt hd⟩
    have hr := low_destination_rejected_elsewhere I π j hprimary pre hd
    rw [← load_eq_get] at hr
    change Q < load s i.val
    rw [show load s i.val = load (stateAfter I π j.val) i.val by
      change load (stateAfter I π (j.val+1)) i.val = _
      rw [load_succ, if_neg hd, add_zero]]
    linarith only [hr, hsize]
  have hAB : (∑ b ∈ A, shortfall (load s b)) = ∑ b ∈ B, shortfall (load s b) := by
    symm
    rw [show B = A.filter (fun b => load s b ≤ 3 / 4) by rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h
    · rfl
    · unfold shortfall
      exact (max_eq_left (by have hh := lt_of_not_ge h; linarith only [hh])).symm
  have hA : otherDeficit I π j = ∑ b ∈ A, shortfall (load s b) := by
    unfold otherDeficit
    rw [show A = _ by rfl, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro b _
    change shortfall (s.get b) = shortfall (load s b.val)
    rw [load_eq_get s b]
  rw [hA, hAB]
  by_cases hB : B.Nonempty
  · let b₀ := B.min' hB
    let C := B.filter (DustCrosses I π t Q)
    let E := insert b₀ C
    have hb₀ : b₀ ∈ B := Finset.min'_mem _ _
    have hE : E ⊆ B := Finset.insert_subset_iff.mpr ⟨hb₀, Finset.filter_subset _ _⟩
    have hQ : 1 / 2 ≤ Q := by dsimp [Q]; linarith only [hx.2]
    have hCx : C.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro b hb c hc
      obtain ⟨hbl, hbq⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcl, hcq⟩ := Finset.mem_filter.mp hc
      exact dust_crossing_unique ht hQ (Finset.mem_filter.mp hbl).2 (Finset.mem_filter.mp hcl).2 hbq hcq
    have hEx : E.card ≤ 2 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hCx)
    have hw (b : ℕ) : ∃ V : Finset (Fin I.n), b ∈ B \ E →
        V ⊆ receipts I π b t ∧ shortfall (load s b) ≤ ∑ a ∈ V, fee x (I.size (π a)) := by
      by_cases hb : b ∈ B \ E
      · obtain ⟨hbB, hbE⟩ := Finset.mem_sdiff.mp hb
        have hh : b₀ < b := lt_of_le_of_ne (Finset.min'_le _ _ hbB)
          (fun h => hbE (Finset.mem_insert.mpr (Or.inl h.symm)))
        obtain ⟨hbA, hbL⟩ := Finset.mem_filter.mp hbB
        rcases light_core_or_crosses ht hh (Finset.mem_filter.mp hb₀).2 hbL hQ (hraw b hbA) with hd | hd | hd
        · exact (hbE (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbB, hd⟩))).elim
        · obtain ⟨u, hu, huBig, huAbove⟩ := hd
          have hload := Finset.single_le_sum (f := fun a => I.size (π a))
            (fun a _ => (I.size_pos (π a)).le) hu
          rw [← load_eq_sum_receipts I π b t ht] at hload
          refine ⟨{u}, fun _ => ⟨Finset.singleton_subset_iff.mpr hu, ?_⟩⟩
          rw [Finset.sum_singleton]
          exact large_core_charge huBig huAbove hload
        · obtain ⟨u, hu, v, hv, huv, hu₀, hu₁, hv₀, hv₁, hp⟩ := hd
          have hsub : ({u,v} : Finset (Fin I.n)) ⊆ receipts I π b t := by
            exact Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
          have hload := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => I.size (π a))
            hsub (fun a _ _ => (I.size_pos (π a)).le)
          rw [Finset.sum_pair huv, ← load_eq_sum_receipts I π b t ht] at hload
          refine ⟨{u,v}, fun _ => ⟨hsub, ?_⟩⟩
          rw [Finset.sum_pair huv]
          exact two_marked_core_charge hx ⟨hu₀,hu₁⟩ ⟨hv₀,hv₁⟩ hp hload
      · exact ⟨∅, fun h => (hb h).elim⟩
    choose W hW using hw
    exact sum_shortfall_le_prefix_fees I π hx B E hE hEx
      (fun b hb => (hraw b (Finset.mem_filter.mp (hE hb)).1).le) W
      (fun b hb => (hW b hb).1) (fun b hb => (hW b hb).2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.sum_empty]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => fee_nonneg hx)
      (mul_nonneg (by norm_num) (by unfold cutWidth; linarith only [hx.1]))

/-- The original fee at the actual marked primary is the equal-size case. -/
theorem actual_other_fee_le (I : Instance) (π : Order I) (j : Fin I.n)
    (hx : IsMarked (I.size (π j))) (hprimary : preLoad I π j ≤ 1 / 2) :
    otherDeficit I π j ≤ (∑ a ∈ positions I (j.val+1), fee (I.size (π j)) (I.size (π a))) +
      2 * cutWidth (I.size (π j)) :=
  actual_other_fee_le_of_size_le I π j hx le_rfl hprimary

def exceptionFee (x : ℝ) : ℝ :=
  match feeMode x with
  | .small => 4 / 3
  | .middle => 2
  | .large => 4

theorem two_width_le_exceptionFee {x : ℝ} (hx : IsMarked x) : 2 * cutWidth x ≤ exceptionFee x := by
  unfold exceptionFee feeMode
  split_ifs with h₀ h₁
  · change 2 * (8*x-2) ≤ 4 / 3
    linarith only [h₀]
  · change 2 * (8*x-2) ≤ 2
    linarith only [h₁]
  · change 2 * (8*x-2) ≤ 4
    linarith only [hx.2]

/-- The gate's estimate is computable from the original prefix even for a
candidate that is not an actual primary. The fees depend only on sizes. -/
def prospective (I : Instance) (π : Order I) (j : Fin I.n) : ℝ :=
  X I π (j.val+1) + (∑ a ∈ positions I (j.val+1), fee (I.size (π j)) (I.size (π a))) +
    exceptionFee (I.size (π j))

theorem prospective_bounds_actual (I : Instance) (π : Order I) (j : Fin I.n)
    (hmarked : IsMarked (I.size (π j))) (hprimary : preLoad I π j ≤ 1 / 2) :
    X I π (j.val+1) + otherDeficit I π j ≤ prospective I π j := by
  have h := actual_other_fee_le I π j hmarked hprimary
  have he := two_width_le_exceptionFee hmarked
  unfold prospective
  linarith only [h, he]

/-- Equation (J) with the actual size-only prospective fee (no geometric fee
premise). The start constraint only identifies the early/late partition. -/
theorem gate_bound_prospective (I : Instance) (π : Order I) (N : Finset (Label I))
    (start : ℕ) (hN : MarkedSet I N) (hEarly : ∀ t < start, arrivals I π N t = ∅) :
    (Z I π : ℝ) ≤ 6 - 3 * D I + earlyPeak I π + latePeak I π N start -
      3 * (retained I π N (prospective I π)).card :=
  gate_bound I π N (prospective I π) start hN hEarly
    (fun j hj hl => prospective_bounds_actual I π j (hN _ hj) hl)

end

end BFAbsolute.Rank78
