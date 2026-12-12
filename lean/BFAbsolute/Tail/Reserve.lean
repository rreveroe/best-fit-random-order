import BFAbsolute.Cut.Return

namespace BFAbsolute.Tail

open BFShared BFAbsolute.Cut

/-- The exception is a particular arrival, not the old bin's accumulated price.
The result does not say that this receipt itself pushes the bin above half. -/
theorem first_receipt (I : Instance) (π : Order I) (c : Fin I.n)
    (hc : c.val + 1 = cutTime I π (1 / 4))
    (hneed : (4 / 3 : ℝ) * load (stateAfter I π (cutTime I π (1 / 4))) (destAt I π c) < debit I π (1 / 4)) :
    ∃ j : Fin I.n, cutTime I π (1 / 4) ≤ j.val ∧ destAt I π j = destAt I π c ∧
      1 / 4 < I.size (π j) ∧ 1 / 2 ≤ price (1 / 4) (I.size (π j)) ∧
      preLoad I π j = load (stateAfter I π (cutTime I π (1 / 4))) (destAt I π c) ∧
      (∀ i : Fin I.n, cutTime I π (1 / 4) ≤ i.val → i.val < j.val →
        destAt I π i = destAt I π c → I.size (π i) ≤ 1 / 4) ∧
      debit I π (1 / 4) ≤ (4 / 3 : ℝ) * load (stateAfter I π (cutTime I π (1 / 4))) (destAt I π c) + 1 / 2 ∧
      ∃ y : Fin I.n, j.val < y.val ∧ oldCount I π (1 / 4) ≤ destAt I π y ∧
        receipts I π (destAt I π y) I.n = {y} ∧ I.size (π y) ≤ 1 / 2 := by
  let q : ℝ := 1 / 4
  let f := cutTime I π q
  let b := destAt I π c
  let a := load (stateAfter I π f) b
  change (4 / 3 : ℝ) * a < debit I π q at hneed
  have hbin : b < (stateAfter I π f).length := by
    change destAt I π c < (stateAfter I π (cutTime I π (1 / 4))).length
    rw [← hc]
    exact destAt_lt I π c
  have ha : 0 < a := load_pos_of_lt I π f b hbin
  have hδ : debit I π q = 1 / 2 := by
    rcases debit_eq_zero_or_half I π q with h | h
    · linarith
    · exact h
  have hlo : a ≤ 1 / 2 := by linarith only [hneed, hδ]
  have hpay : debit I π q ≤ (4 / 3 : ℝ) * a + 1 / 2 := by linarith only [ha, hδ]
  have hex : (lowNew I π q).Nonempty := by
    by_contra hn
    rw [debit, Finset.not_nonempty_iff_eq_empty.mp hn] at hδ
    norm_num at hδ
  obtain ⟨B, hB⟩ := hex
  obtain ⟨hB₀, hB₁⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hB).1
  obtain ⟨y, _, hyhalf, hy, _⟩ := new_bare_medium_of_units_lt_two I π q B hB₀ hB₁ (Finset.mem_filter.mp hB).2
  have hyin : y ∈ receipts I π B I.n := by rw [hy]; simp
  have hyB := (mem_receipts.mp hyin).2
  have hyafter := cut_le_of_new_bin_receipt I π q B hB₀ y hyB
  have hyzero : preLoad I π y = 0 := by
    rw [preLoad, ← hyB, load_eq_sum_receipts I π B y.val y.isLt.le]
    have he : receipts I π B y.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hf : i ∈ receipts I π B I.n := mem_receipts.mpr ⟨i.isLt, (mem_receipts.mp hi).2⟩
      rw [hy, Finset.mem_singleton] at hf
      exact (lt_irrefl _) (hf ▸ (mem_receipts.mp hi).1)
    rw [he, Finset.sum_empty]
  let M := (positions I y.val).filter fun j => f ≤ j.val ∧ destAt I π j = b ∧ q < I.size (π j)
  have hM (i : Fin I.n) : i ∈ M ↔ i.val < y.val ∧ f ≤ i.val ∧ destAt I π i = b ∧ q < I.size (π i) := by
    simp only [M, Finset.mem_filter, mem_positions]
  have hn : M.Nonempty := by
    by_contra hn
    have hno (i : Fin I.n) (hi : f ≤ i.val) (hiy : i.val < y.val) (hd : b = destAt I π i) : I.size (π i) ≤ q := by
      apply le_of_not_gt
      intro hiq
      exact hn ⟨i, (hM i).mpr ⟨hiy, hi, hd.symm, hiq⟩⟩
    have hconst := load_fixed_below_half I π q b hlo y.val hyafter y.isLt.le hno
    let i : Fin (stateAfter I π y.val).length :=
      ⟨b, hbin.trans_le (length_mono_between I π hyafter y.isLt.le)⟩
    have hre := (target_eq_none_iff _ _).mp (target_none_of_preLoad_zero I π y hyzero) i
    rw [load_eq_get _ i] at hconst
    change (stateAfter I π y.val).get i = a at hconst
    linarith only [hconst, hre, hlo, hyhalf]
  let j := M.min' hn
  obtain ⟨hjy, hjf, hjb, hjq⟩ := (hM j).mp (Finset.min'_mem M hn)
  have hfirst (i : Fin I.n) (hi : f ≤ i.val) (hij : i.val < j.val) (he : destAt I π i = b) : I.size (π i) ≤ q := by
    apply le_of_not_gt
    intro hiq
    have hm := (hM i).mpr ⟨hij.trans hjy, hi, he, hiq⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ hm)) hij
  have hpre : preLoad I π j = a := by
    rw [preLoad, hjb]
    exact load_fixed_below_half I π q b hlo j.val hjf j.isLt.le (fun i hi hij hd => hfirst i hi hij hd.symm)
  exact ⟨j, hjf, hjb, hjq, half_le_price_of_core _ _ hjq, hpre, hfirst, hpay,
    y, hjy, hyB ▸ hB₀, hyB ▸ hy, hyhalf⟩

end BFAbsolute.Tail
