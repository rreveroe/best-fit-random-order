import BFAsymptotic.PackedNode2Data
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.PackedNode2
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def rootOK (i : Fin numRows) : Bool := rowPackedOK (numRows-1) 2 row 22 i
def block (b : ℕ) : Bool := ((List.finRange numRows).drop (b*14) |>.take 14).all rootOK

private theorem block0 : block 0 = true := by decide +kernel
private theorem block1 : block 1 = true := by decide +kernel
private theorem block2 : block 2 = true := by decide +kernel
private theorem block3 : block 3 = true := by decide +kernel
private theorem block4 : block 4 = true := by decide +kernel
private theorem block5 : block 5 = true := by decide +kernel
private theorem block6 : block 6 = true := by decide +kernel
private theorem block7 : block 7 = true := by decide +kernel
private theorem block8 : block 8 = true := by decide +kernel
private theorem block9 : block 9 = true := by decide +kernel
private theorem block10 : block 10 = true := by decide +kernel
private theorem block11 : block 11 = true := by decide +kernel
private theorem block12 : block 12 = true := by decide +kernel
private theorem block13 : block 13 = true := by decide +kernel
private theorem block14 : block 14 = true := by decide +kernel
private theorem block15 : block 15 = true := by decide +kernel
private theorem block16 : block 16 = true := by decide +kernel
private theorem block17 : block 17 = true := by decide +kernel
private theorem block18 : block 18 = true := by decide +kernel
private theorem block19 : block 19 = true := by decide +kernel
private theorem block20 : block 20 = true := by decide +kernel

private theorem cert_range_0_2 (b : ℕ) (hl : 0 ≤ b) (hh : b < 2) : block b = true := by
  by_cases hm : b < 1
  · have he : b = 0 := by omega
    rw [he]; exact block0
  · have he : b = 1 := by omega
    rw [he]; exact block1

private theorem cert_range_3_5 (b : ℕ) (hl : 3 ≤ b) (hh : b < 5) : block b = true := by
  by_cases hm : b < 4
  · have he : b = 3 := by omega
    rw [he]; exact block3
  · have he : b = 4 := by omega
    rw [he]; exact block4

private theorem cert_range_2_5 (b : ℕ) (hl : 2 ≤ b) (hh : b < 5) : block b = true := by
  by_cases hm : b < 3
  · have he : b = 2 := by omega
    rw [he]; exact block2
  · exact cert_range_3_5 b (by omega) (by omega)

private theorem cert_range_0_5 (b : ℕ) (hl : 0 ≤ b) (hh : b < 5) : block b = true := by
  by_cases hm : b < 2
  · exact cert_range_0_2 b (by omega) (by omega)
  · exact cert_range_2_5 b (by omega) (by omega)

private theorem cert_range_5_7 (b : ℕ) (hl : 5 ≤ b) (hh : b < 7) : block b = true := by
  by_cases hm : b < 6
  · have he : b = 5 := by omega
    rw [he]; exact block5
  · have he : b = 6 := by omega
    rw [he]; exact block6

private theorem cert_range_8_10 (b : ℕ) (hl : 8 ≤ b) (hh : b < 10) : block b = true := by
  by_cases hm : b < 9
  · have he : b = 8 := by omega
    rw [he]; exact block8
  · have he : b = 9 := by omega
    rw [he]; exact block9

private theorem cert_range_7_10 (b : ℕ) (hl : 7 ≤ b) (hh : b < 10) : block b = true := by
  by_cases hm : b < 8
  · have he : b = 7 := by omega
    rw [he]; exact block7
  · exact cert_range_8_10 b (by omega) (by omega)

private theorem cert_range_5_10 (b : ℕ) (hl : 5 ≤ b) (hh : b < 10) : block b = true := by
  by_cases hm : b < 7
  · exact cert_range_5_7 b (by omega) (by omega)
  · exact cert_range_7_10 b (by omega) (by omega)

private theorem cert_range_0_10 (b : ℕ) (hl : 0 ≤ b) (hh : b < 10) : block b = true := by
  by_cases hm : b < 5
  · exact cert_range_0_5 b (by omega) (by omega)
  · exact cert_range_5_10 b (by omega) (by omega)

private theorem cert_range_10_12 (b : ℕ) (hl : 10 ≤ b) (hh : b < 12) : block b = true := by
  by_cases hm : b < 11
  · have he : b = 10 := by omega
    rw [he]; exact block10
  · have he : b = 11 := by omega
    rw [he]; exact block11

private theorem cert_range_13_15 (b : ℕ) (hl : 13 ≤ b) (hh : b < 15) : block b = true := by
  by_cases hm : b < 14
  · have he : b = 13 := by omega
    rw [he]; exact block13
  · have he : b = 14 := by omega
    rw [he]; exact block14

private theorem cert_range_12_15 (b : ℕ) (hl : 12 ≤ b) (hh : b < 15) : block b = true := by
  by_cases hm : b < 13
  · have he : b = 12 := by omega
    rw [he]; exact block12
  · exact cert_range_13_15 b (by omega) (by omega)

private theorem cert_range_10_15 (b : ℕ) (hl : 10 ≤ b) (hh : b < 15) : block b = true := by
  by_cases hm : b < 12
  · exact cert_range_10_12 b (by omega) (by omega)
  · exact cert_range_12_15 b (by omega) (by omega)

private theorem cert_range_16_18 (b : ℕ) (hl : 16 ≤ b) (hh : b < 18) : block b = true := by
  by_cases hm : b < 17
  · have he : b = 16 := by omega
    rw [he]; exact block16
  · have he : b = 17 := by omega
    rw [he]; exact block17

private theorem cert_range_15_18 (b : ℕ) (hl : 15 ≤ b) (hh : b < 18) : block b = true := by
  by_cases hm : b < 16
  · have he : b = 15 := by omega
    rw [he]; exact block15
  · exact cert_range_16_18 b (by omega) (by omega)

private theorem cert_range_19_21 (b : ℕ) (hl : 19 ≤ b) (hh : b < 21) : block b = true := by
  by_cases hm : b < 20
  · have he : b = 19 := by omega
    rw [he]; exact block19
  · have he : b = 20 := by omega
    rw [he]; exact block20

private theorem cert_range_18_21 (b : ℕ) (hl : 18 ≤ b) (hh : b < 21) : block b = true := by
  by_cases hm : b < 19
  · have he : b = 18 := by omega
    rw [he]; exact block18
  · exact cert_range_19_21 b (by omega) (by omega)

private theorem cert_range_15_21 (b : ℕ) (hl : 15 ≤ b) (hh : b < 21) : block b = true := by
  by_cases hm : b < 18
  · exact cert_range_15_18 b (by omega) (by omega)
  · exact cert_range_18_21 b (by omega) (by omega)

private theorem cert_range_10_21 (b : ℕ) (hl : 10 ≤ b) (hh : b < 21) : block b = true := by
  by_cases hm : b < 15
  · exact cert_range_10_15 b (by omega) (by omega)
  · exact cert_range_15_21 b (by omega) (by omega)

private theorem cert_range_0_21 (b : ℕ) (hl : 0 ≤ b) (hh : b < 21) : block b = true := by
  by_cases hm : b < 10
  · exact cert_range_0_10 b (by omega) (by omega)
  · exact cert_range_10_21 b (by omega) (by omega)

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 21 := by have := i.isLt; change i.val < 285 at this; omega
  have h : block (i.val/14) = true := cert_range_0_21 _ (Nat.zero_le _) hi
  apply List.all_eq_true.mp h
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val%14, ?_, ?_⟩
  · have hi := i.isLt; simp only [List.length_take,List.length_drop,List.length_finRange]; omega
  · apply Fin.ext
    simp only [List.getElem_take,List.getElem_drop,List.getElem_finRange]
    change i.val/14*14+i.val%14=i.val
    omega

private theorem edgeMass : (∑ a, codeMass 2 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 2 a) = 23*2 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 8).all (fun a => decide (codeMass 2 a = (codeWeights 2 a : ℚ)/(23*2 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 1
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*2 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*2 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 2 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 2 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel) checked, endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.PackedNode2
