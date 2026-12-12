import BFAsymptotic.PackedNode3Data
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.PackedNode3
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def rootOK (i : Fin numRows) : Bool := rowPackedOK (numRows-1) 3 row 22 i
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
private theorem block21 : block 21 = true := by decide +kernel
private theorem block22 : block 22 = true := by decide +kernel
private theorem block23 : block 23 = true := by decide +kernel
private theorem block24 : block 24 = true := by decide +kernel
private theorem block25 : block 25 = true := by decide +kernel
private theorem block26 : block 26 = true := by decide +kernel
private theorem block27 : block 27 = true := by decide +kernel
private theorem block28 : block 28 = true := by decide +kernel
private theorem block29 : block 29 = true := by decide +kernel
private theorem block30 : block 30 = true := by decide +kernel
private theorem block31 : block 31 = true := by decide +kernel
private theorem block32 : block 32 = true := by decide +kernel
private theorem block33 : block 33 = true := by decide +kernel
private theorem block34 : block 34 = true := by decide +kernel
private theorem block35 : block 35 = true := by decide +kernel
private theorem block36 : block 36 = true := by decide +kernel
private theorem block37 : block 37 = true := by decide +kernel
private theorem block38 : block 38 = true := by decide +kernel
private theorem block39 : block 39 = true := by decide +kernel
private theorem block40 : block 40 = true := by decide +kernel
private theorem block41 : block 41 = true := by decide +kernel
private theorem block42 : block 42 = true := by decide +kernel
private theorem block43 : block 43 = true := by decide +kernel
private theorem block44 : block 44 = true := by decide +kernel
private theorem block45 : block 45 = true := by decide +kernel
private theorem block46 : block 46 = true := by decide +kernel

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

private theorem cert_range_6_8 (b : ℕ) (hl : 6 ≤ b) (hh : b < 8) : block b = true := by
  by_cases hm : b < 7
  · have he : b = 6 := by omega
    rw [he]; exact block6
  · have he : b = 7 := by omega
    rw [he]; exact block7

private theorem cert_range_5_8 (b : ℕ) (hl : 5 ≤ b) (hh : b < 8) : block b = true := by
  by_cases hm : b < 6
  · have he : b = 5 := by omega
    rw [he]; exact block5
  · exact cert_range_6_8 b (by omega) (by omega)

private theorem cert_range_9_11 (b : ℕ) (hl : 9 ≤ b) (hh : b < 11) : block b = true := by
  by_cases hm : b < 10
  · have he : b = 9 := by omega
    rw [he]; exact block9
  · have he : b = 10 := by omega
    rw [he]; exact block10

private theorem cert_range_8_11 (b : ℕ) (hl : 8 ≤ b) (hh : b < 11) : block b = true := by
  by_cases hm : b < 9
  · have he : b = 8 := by omega
    rw [he]; exact block8
  · exact cert_range_9_11 b (by omega) (by omega)

private theorem cert_range_5_11 (b : ℕ) (hl : 5 ≤ b) (hh : b < 11) : block b = true := by
  by_cases hm : b < 8
  · exact cert_range_5_8 b (by omega) (by omega)
  · exact cert_range_8_11 b (by omega) (by omega)

private theorem cert_range_0_11 (b : ℕ) (hl : 0 ≤ b) (hh : b < 11) : block b = true := by
  by_cases hm : b < 5
  · exact cert_range_0_5 b (by omega) (by omega)
  · exact cert_range_5_11 b (by omega) (by omega)

private theorem cert_range_12_14 (b : ℕ) (hl : 12 ≤ b) (hh : b < 14) : block b = true := by
  by_cases hm : b < 13
  · have he : b = 12 := by omega
    rw [he]; exact block12
  · have he : b = 13 := by omega
    rw [he]; exact block13

private theorem cert_range_11_14 (b : ℕ) (hl : 11 ≤ b) (hh : b < 14) : block b = true := by
  by_cases hm : b < 12
  · have he : b = 11 := by omega
    rw [he]; exact block11
  · exact cert_range_12_14 b (by omega) (by omega)

private theorem cert_range_15_17 (b : ℕ) (hl : 15 ≤ b) (hh : b < 17) : block b = true := by
  by_cases hm : b < 16
  · have he : b = 15 := by omega
    rw [he]; exact block15
  · have he : b = 16 := by omega
    rw [he]; exact block16

private theorem cert_range_14_17 (b : ℕ) (hl : 14 ≤ b) (hh : b < 17) : block b = true := by
  by_cases hm : b < 15
  · have he : b = 14 := by omega
    rw [he]; exact block14
  · exact cert_range_15_17 b (by omega) (by omega)

private theorem cert_range_11_17 (b : ℕ) (hl : 11 ≤ b) (hh : b < 17) : block b = true := by
  by_cases hm : b < 14
  · exact cert_range_11_14 b (by omega) (by omega)
  · exact cert_range_14_17 b (by omega) (by omega)

private theorem cert_range_18_20 (b : ℕ) (hl : 18 ≤ b) (hh : b < 20) : block b = true := by
  by_cases hm : b < 19
  · have he : b = 18 := by omega
    rw [he]; exact block18
  · have he : b = 19 := by omega
    rw [he]; exact block19

private theorem cert_range_17_20 (b : ℕ) (hl : 17 ≤ b) (hh : b < 20) : block b = true := by
  by_cases hm : b < 18
  · have he : b = 17 := by omega
    rw [he]; exact block17
  · exact cert_range_18_20 b (by omega) (by omega)

private theorem cert_range_21_23 (b : ℕ) (hl : 21 ≤ b) (hh : b < 23) : block b = true := by
  by_cases hm : b < 22
  · have he : b = 21 := by omega
    rw [he]; exact block21
  · have he : b = 22 := by omega
    rw [he]; exact block22

private theorem cert_range_20_23 (b : ℕ) (hl : 20 ≤ b) (hh : b < 23) : block b = true := by
  by_cases hm : b < 21
  · have he : b = 20 := by omega
    rw [he]; exact block20
  · exact cert_range_21_23 b (by omega) (by omega)

private theorem cert_range_17_23 (b : ℕ) (hl : 17 ≤ b) (hh : b < 23) : block b = true := by
  by_cases hm : b < 20
  · exact cert_range_17_20 b (by omega) (by omega)
  · exact cert_range_20_23 b (by omega) (by omega)

private theorem cert_range_11_23 (b : ℕ) (hl : 11 ≤ b) (hh : b < 23) : block b = true := by
  by_cases hm : b < 17
  · exact cert_range_11_17 b (by omega) (by omega)
  · exact cert_range_17_23 b (by omega) (by omega)

private theorem cert_range_0_23 (b : ℕ) (hl : 0 ≤ b) (hh : b < 23) : block b = true := by
  by_cases hm : b < 11
  · exact cert_range_0_11 b (by omega) (by omega)
  · exact cert_range_11_23 b (by omega) (by omega)

private theorem cert_range_24_26 (b : ℕ) (hl : 24 ≤ b) (hh : b < 26) : block b = true := by
  by_cases hm : b < 25
  · have he : b = 24 := by omega
    rw [he]; exact block24
  · have he : b = 25 := by omega
    rw [he]; exact block25

private theorem cert_range_23_26 (b : ℕ) (hl : 23 ≤ b) (hh : b < 26) : block b = true := by
  by_cases hm : b < 24
  · have he : b = 23 := by omega
    rw [he]; exact block23
  · exact cert_range_24_26 b (by omega) (by omega)

private theorem cert_range_27_29 (b : ℕ) (hl : 27 ≤ b) (hh : b < 29) : block b = true := by
  by_cases hm : b < 28
  · have he : b = 27 := by omega
    rw [he]; exact block27
  · have he : b = 28 := by omega
    rw [he]; exact block28

private theorem cert_range_26_29 (b : ℕ) (hl : 26 ≤ b) (hh : b < 29) : block b = true := by
  by_cases hm : b < 27
  · have he : b = 26 := by omega
    rw [he]; exact block26
  · exact cert_range_27_29 b (by omega) (by omega)

private theorem cert_range_23_29 (b : ℕ) (hl : 23 ≤ b) (hh : b < 29) : block b = true := by
  by_cases hm : b < 26
  · exact cert_range_23_26 b (by omega) (by omega)
  · exact cert_range_26_29 b (by omega) (by omega)

private theorem cert_range_30_32 (b : ℕ) (hl : 30 ≤ b) (hh : b < 32) : block b = true := by
  by_cases hm : b < 31
  · have he : b = 30 := by omega
    rw [he]; exact block30
  · have he : b = 31 := by omega
    rw [he]; exact block31

private theorem cert_range_29_32 (b : ℕ) (hl : 29 ≤ b) (hh : b < 32) : block b = true := by
  by_cases hm : b < 30
  · have he : b = 29 := by omega
    rw [he]; exact block29
  · exact cert_range_30_32 b (by omega) (by omega)

private theorem cert_range_33_35 (b : ℕ) (hl : 33 ≤ b) (hh : b < 35) : block b = true := by
  by_cases hm : b < 34
  · have he : b = 33 := by omega
    rw [he]; exact block33
  · have he : b = 34 := by omega
    rw [he]; exact block34

private theorem cert_range_32_35 (b : ℕ) (hl : 32 ≤ b) (hh : b < 35) : block b = true := by
  by_cases hm : b < 33
  · have he : b = 32 := by omega
    rw [he]; exact block32
  · exact cert_range_33_35 b (by omega) (by omega)

private theorem cert_range_29_35 (b : ℕ) (hl : 29 ≤ b) (hh : b < 35) : block b = true := by
  by_cases hm : b < 32
  · exact cert_range_29_32 b (by omega) (by omega)
  · exact cert_range_32_35 b (by omega) (by omega)

private theorem cert_range_23_35 (b : ℕ) (hl : 23 ≤ b) (hh : b < 35) : block b = true := by
  by_cases hm : b < 29
  · exact cert_range_23_29 b (by omega) (by omega)
  · exact cert_range_29_35 b (by omega) (by omega)

private theorem cert_range_36_38 (b : ℕ) (hl : 36 ≤ b) (hh : b < 38) : block b = true := by
  by_cases hm : b < 37
  · have he : b = 36 := by omega
    rw [he]; exact block36
  · have he : b = 37 := by omega
    rw [he]; exact block37

private theorem cert_range_35_38 (b : ℕ) (hl : 35 ≤ b) (hh : b < 38) : block b = true := by
  by_cases hm : b < 36
  · have he : b = 35 := by omega
    rw [he]; exact block35
  · exact cert_range_36_38 b (by omega) (by omega)

private theorem cert_range_39_41 (b : ℕ) (hl : 39 ≤ b) (hh : b < 41) : block b = true := by
  by_cases hm : b < 40
  · have he : b = 39 := by omega
    rw [he]; exact block39
  · have he : b = 40 := by omega
    rw [he]; exact block40

private theorem cert_range_38_41 (b : ℕ) (hl : 38 ≤ b) (hh : b < 41) : block b = true := by
  by_cases hm : b < 39
  · have he : b = 38 := by omega
    rw [he]; exact block38
  · exact cert_range_39_41 b (by omega) (by omega)

private theorem cert_range_35_41 (b : ℕ) (hl : 35 ≤ b) (hh : b < 41) : block b = true := by
  by_cases hm : b < 38
  · exact cert_range_35_38 b (by omega) (by omega)
  · exact cert_range_38_41 b (by omega) (by omega)

private theorem cert_range_42_44 (b : ℕ) (hl : 42 ≤ b) (hh : b < 44) : block b = true := by
  by_cases hm : b < 43
  · have he : b = 42 := by omega
    rw [he]; exact block42
  · have he : b = 43 := by omega
    rw [he]; exact block43

private theorem cert_range_41_44 (b : ℕ) (hl : 41 ≤ b) (hh : b < 44) : block b = true := by
  by_cases hm : b < 42
  · have he : b = 41 := by omega
    rw [he]; exact block41
  · exact cert_range_42_44 b (by omega) (by omega)

private theorem cert_range_45_47 (b : ℕ) (hl : 45 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 46
  · have he : b = 45 := by omega
    rw [he]; exact block45
  · have he : b = 46 := by omega
    rw [he]; exact block46

private theorem cert_range_44_47 (b : ℕ) (hl : 44 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 45
  · have he : b = 44 := by omega
    rw [he]; exact block44
  · exact cert_range_45_47 b (by omega) (by omega)

private theorem cert_range_41_47 (b : ℕ) (hl : 41 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 44
  · exact cert_range_41_44 b (by omega) (by omega)
  · exact cert_range_44_47 b (by omega) (by omega)

private theorem cert_range_35_47 (b : ℕ) (hl : 35 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 41
  · exact cert_range_35_41 b (by omega) (by omega)
  · exact cert_range_41_47 b (by omega) (by omega)

private theorem cert_range_23_47 (b : ℕ) (hl : 23 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 35
  · exact cert_range_23_35 b (by omega) (by omega)
  · exact cert_range_35_47 b (by omega) (by omega)

private theorem cert_range_0_47 (b : ℕ) (hl : 0 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 23
  · exact cert_range_0_23 b (by omega) (by omega)
  · exact cert_range_23_47 b (by omega) (by omega)

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 47 := by have := i.isLt; change i.val < 648 at this; omega
  have h : block (i.val/14) = true := cert_range_0_47 _ (Nat.zero_le _) hi
  apply List.all_eq_true.mp h
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val%14, ?_, ?_⟩
  · have hi := i.isLt; simp only [List.length_take,List.length_drop,List.length_finRange]; omega
  · apply Fin.ext
    simp only [List.getElem_take,List.getElem_drop,List.getElem_finRange]
    change i.val/14*14+i.val%14=i.val
    omega

private theorem edgeMass : (∑ a, codeMass 3 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 3 a) = 23*3 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 10).all (fun a => decide (codeMass 3 a = (codeWeights 3 a : ℚ)/(23*3 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 2
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*3 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*3 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 3 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 3 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel) checked, endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.PackedNode3
