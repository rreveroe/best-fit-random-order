import BFAsymptotic.PackedNode4Data
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.PackedNode4
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

def rootOK (i : Fin numRows) : Bool := rowPackedOK (numRows-1) 4 row 22 i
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
private theorem block47 : block 47 = true := by decide +kernel
private theorem block48 : block 48 = true := by decide +kernel
private theorem block49 : block 49 = true := by decide +kernel
private theorem block50 : block 50 = true := by decide +kernel
private theorem block51 : block 51 = true := by decide +kernel
private theorem block52 : block 52 = true := by decide +kernel
private theorem block53 : block 53 = true := by decide +kernel
private theorem block54 : block 54 = true := by decide +kernel
private theorem block55 : block 55 = true := by decide +kernel
private theorem block56 : block 56 = true := by decide +kernel
private theorem block57 : block 57 = true := by decide +kernel
private theorem block58 : block 58 = true := by decide +kernel
private theorem block59 : block 59 = true := by decide +kernel
private theorem block60 : block 60 = true := by decide +kernel
private theorem block61 : block 61 = true := by decide +kernel
private theorem block62 : block 62 = true := by decide +kernel
private theorem block63 : block 63 = true := by decide +kernel
private theorem block64 : block 64 = true := by decide +kernel
private theorem block65 : block 65 = true := by decide +kernel
private theorem block66 : block 66 = true := by decide +kernel
private theorem block67 : block 67 = true := by decide +kernel
private theorem block68 : block 68 = true := by decide +kernel
private theorem block69 : block 69 = true := by decide +kernel
private theorem block70 : block 70 = true := by decide +kernel
private theorem block71 : block 71 = true := by decide +kernel
private theorem block72 : block 72 = true := by decide +kernel
private theorem block73 : block 73 = true := by decide +kernel
private theorem block74 : block 74 = true := by decide +kernel
private theorem block75 : block 75 = true := by decide +kernel
private theorem block76 : block 76 = true := by decide +kernel
private theorem block77 : block 77 = true := by decide +kernel
private theorem block78 : block 78 = true := by decide +kernel
private theorem block79 : block 79 = true := by decide +kernel
private theorem block80 : block 80 = true := by decide +kernel
private theorem block81 : block 81 = true := by decide +kernel
private theorem block82 : block 82 = true := by decide +kernel
private theorem block83 : block 83 = true := by decide +kernel
private theorem block84 : block 84 = true := by decide +kernel
private theorem block85 : block 85 = true := by decide +kernel
private theorem block86 : block 86 = true := by decide +kernel
private theorem block87 : block 87 = true := by decide +kernel
private theorem block88 : block 88 = true := by decide +kernel
private theorem block89 : block 89 = true := by decide +kernel
private theorem block90 : block 90 = true := by decide +kernel
private theorem block91 : block 91 = true := by decide +kernel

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

private theorem cert_range_23_25 (b : ℕ) (hl : 23 ≤ b) (hh : b < 25) : block b = true := by
  by_cases hm : b < 24
  · have he : b = 23 := by omega
    rw [he]; exact block23
  · have he : b = 24 := by omega
    rw [he]; exact block24

private theorem cert_range_26_28 (b : ℕ) (hl : 26 ≤ b) (hh : b < 28) : block b = true := by
  by_cases hm : b < 27
  · have he : b = 26 := by omega
    rw [he]; exact block26
  · have he : b = 27 := by omega
    rw [he]; exact block27

private theorem cert_range_25_28 (b : ℕ) (hl : 25 ≤ b) (hh : b < 28) : block b = true := by
  by_cases hm : b < 26
  · have he : b = 25 := by omega
    rw [he]; exact block25
  · exact cert_range_26_28 b (by omega) (by omega)

private theorem cert_range_23_28 (b : ℕ) (hl : 23 ≤ b) (hh : b < 28) : block b = true := by
  by_cases hm : b < 25
  · exact cert_range_23_25 b (by omega) (by omega)
  · exact cert_range_25_28 b (by omega) (by omega)

private theorem cert_range_29_31 (b : ℕ) (hl : 29 ≤ b) (hh : b < 31) : block b = true := by
  by_cases hm : b < 30
  · have he : b = 29 := by omega
    rw [he]; exact block29
  · have he : b = 30 := by omega
    rw [he]; exact block30

private theorem cert_range_28_31 (b : ℕ) (hl : 28 ≤ b) (hh : b < 31) : block b = true := by
  by_cases hm : b < 29
  · have he : b = 28 := by omega
    rw [he]; exact block28
  · exact cert_range_29_31 b (by omega) (by omega)

private theorem cert_range_32_34 (b : ℕ) (hl : 32 ≤ b) (hh : b < 34) : block b = true := by
  by_cases hm : b < 33
  · have he : b = 32 := by omega
    rw [he]; exact block32
  · have he : b = 33 := by omega
    rw [he]; exact block33

private theorem cert_range_31_34 (b : ℕ) (hl : 31 ≤ b) (hh : b < 34) : block b = true := by
  by_cases hm : b < 32
  · have he : b = 31 := by omega
    rw [he]; exact block31
  · exact cert_range_32_34 b (by omega) (by omega)

private theorem cert_range_28_34 (b : ℕ) (hl : 28 ≤ b) (hh : b < 34) : block b = true := by
  by_cases hm : b < 31
  · exact cert_range_28_31 b (by omega) (by omega)
  · exact cert_range_31_34 b (by omega) (by omega)

private theorem cert_range_23_34 (b : ℕ) (hl : 23 ≤ b) (hh : b < 34) : block b = true := by
  by_cases hm : b < 28
  · exact cert_range_23_28 b (by omega) (by omega)
  · exact cert_range_28_34 b (by omega) (by omega)

private theorem cert_range_35_37 (b : ℕ) (hl : 35 ≤ b) (hh : b < 37) : block b = true := by
  by_cases hm : b < 36
  · have he : b = 35 := by omega
    rw [he]; exact block35
  · have he : b = 36 := by omega
    rw [he]; exact block36

private theorem cert_range_34_37 (b : ℕ) (hl : 34 ≤ b) (hh : b < 37) : block b = true := by
  by_cases hm : b < 35
  · have he : b = 34 := by omega
    rw [he]; exact block34
  · exact cert_range_35_37 b (by omega) (by omega)

private theorem cert_range_38_40 (b : ℕ) (hl : 38 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 39
  · have he : b = 38 := by omega
    rw [he]; exact block38
  · have he : b = 39 := by omega
    rw [he]; exact block39

private theorem cert_range_37_40 (b : ℕ) (hl : 37 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 38
  · have he : b = 37 := by omega
    rw [he]; exact block37
  · exact cert_range_38_40 b (by omega) (by omega)

private theorem cert_range_34_40 (b : ℕ) (hl : 34 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 37
  · exact cert_range_34_37 b (by omega) (by omega)
  · exact cert_range_37_40 b (by omega) (by omega)

private theorem cert_range_41_43 (b : ℕ) (hl : 41 ≤ b) (hh : b < 43) : block b = true := by
  by_cases hm : b < 42
  · have he : b = 41 := by omega
    rw [he]; exact block41
  · have he : b = 42 := by omega
    rw [he]; exact block42

private theorem cert_range_40_43 (b : ℕ) (hl : 40 ≤ b) (hh : b < 43) : block b = true := by
  by_cases hm : b < 41
  · have he : b = 40 := by omega
    rw [he]; exact block40
  · exact cert_range_41_43 b (by omega) (by omega)

private theorem cert_range_44_46 (b : ℕ) (hl : 44 ≤ b) (hh : b < 46) : block b = true := by
  by_cases hm : b < 45
  · have he : b = 44 := by omega
    rw [he]; exact block44
  · have he : b = 45 := by omega
    rw [he]; exact block45

private theorem cert_range_43_46 (b : ℕ) (hl : 43 ≤ b) (hh : b < 46) : block b = true := by
  by_cases hm : b < 44
  · have he : b = 43 := by omega
    rw [he]; exact block43
  · exact cert_range_44_46 b (by omega) (by omega)

private theorem cert_range_40_46 (b : ℕ) (hl : 40 ≤ b) (hh : b < 46) : block b = true := by
  by_cases hm : b < 43
  · exact cert_range_40_43 b (by omega) (by omega)
  · exact cert_range_43_46 b (by omega) (by omega)

private theorem cert_range_34_46 (b : ℕ) (hl : 34 ≤ b) (hh : b < 46) : block b = true := by
  by_cases hm : b < 40
  · exact cert_range_34_40 b (by omega) (by omega)
  · exact cert_range_40_46 b (by omega) (by omega)

private theorem cert_range_23_46 (b : ℕ) (hl : 23 ≤ b) (hh : b < 46) : block b = true := by
  by_cases hm : b < 34
  · exact cert_range_23_34 b (by omega) (by omega)
  · exact cert_range_34_46 b (by omega) (by omega)

private theorem cert_range_0_46 (b : ℕ) (hl : 0 ≤ b) (hh : b < 46) : block b = true := by
  by_cases hm : b < 23
  · exact cert_range_0_23 b (by omega) (by omega)
  · exact cert_range_23_46 b (by omega) (by omega)

private theorem cert_range_46_48 (b : ℕ) (hl : 46 ≤ b) (hh : b < 48) : block b = true := by
  by_cases hm : b < 47
  · have he : b = 46 := by omega
    rw [he]; exact block46
  · have he : b = 47 := by omega
    rw [he]; exact block47

private theorem cert_range_49_51 (b : ℕ) (hl : 49 ≤ b) (hh : b < 51) : block b = true := by
  by_cases hm : b < 50
  · have he : b = 49 := by omega
    rw [he]; exact block49
  · have he : b = 50 := by omega
    rw [he]; exact block50

private theorem cert_range_48_51 (b : ℕ) (hl : 48 ≤ b) (hh : b < 51) : block b = true := by
  by_cases hm : b < 49
  · have he : b = 48 := by omega
    rw [he]; exact block48
  · exact cert_range_49_51 b (by omega) (by omega)

private theorem cert_range_46_51 (b : ℕ) (hl : 46 ≤ b) (hh : b < 51) : block b = true := by
  by_cases hm : b < 48
  · exact cert_range_46_48 b (by omega) (by omega)
  · exact cert_range_48_51 b (by omega) (by omega)

private theorem cert_range_52_54 (b : ℕ) (hl : 52 ≤ b) (hh : b < 54) : block b = true := by
  by_cases hm : b < 53
  · have he : b = 52 := by omega
    rw [he]; exact block52
  · have he : b = 53 := by omega
    rw [he]; exact block53

private theorem cert_range_51_54 (b : ℕ) (hl : 51 ≤ b) (hh : b < 54) : block b = true := by
  by_cases hm : b < 52
  · have he : b = 51 := by omega
    rw [he]; exact block51
  · exact cert_range_52_54 b (by omega) (by omega)

private theorem cert_range_55_57 (b : ℕ) (hl : 55 ≤ b) (hh : b < 57) : block b = true := by
  by_cases hm : b < 56
  · have he : b = 55 := by omega
    rw [he]; exact block55
  · have he : b = 56 := by omega
    rw [he]; exact block56

private theorem cert_range_54_57 (b : ℕ) (hl : 54 ≤ b) (hh : b < 57) : block b = true := by
  by_cases hm : b < 55
  · have he : b = 54 := by omega
    rw [he]; exact block54
  · exact cert_range_55_57 b (by omega) (by omega)

private theorem cert_range_51_57 (b : ℕ) (hl : 51 ≤ b) (hh : b < 57) : block b = true := by
  by_cases hm : b < 54
  · exact cert_range_51_54 b (by omega) (by omega)
  · exact cert_range_54_57 b (by omega) (by omega)

private theorem cert_range_46_57 (b : ℕ) (hl : 46 ≤ b) (hh : b < 57) : block b = true := by
  by_cases hm : b < 51
  · exact cert_range_46_51 b (by omega) (by omega)
  · exact cert_range_51_57 b (by omega) (by omega)

private theorem cert_range_58_60 (b : ℕ) (hl : 58 ≤ b) (hh : b < 60) : block b = true := by
  by_cases hm : b < 59
  · have he : b = 58 := by omega
    rw [he]; exact block58
  · have he : b = 59 := by omega
    rw [he]; exact block59

private theorem cert_range_57_60 (b : ℕ) (hl : 57 ≤ b) (hh : b < 60) : block b = true := by
  by_cases hm : b < 58
  · have he : b = 57 := by omega
    rw [he]; exact block57
  · exact cert_range_58_60 b (by omega) (by omega)

private theorem cert_range_61_63 (b : ℕ) (hl : 61 ≤ b) (hh : b < 63) : block b = true := by
  by_cases hm : b < 62
  · have he : b = 61 := by omega
    rw [he]; exact block61
  · have he : b = 62 := by omega
    rw [he]; exact block62

private theorem cert_range_60_63 (b : ℕ) (hl : 60 ≤ b) (hh : b < 63) : block b = true := by
  by_cases hm : b < 61
  · have he : b = 60 := by omega
    rw [he]; exact block60
  · exact cert_range_61_63 b (by omega) (by omega)

private theorem cert_range_57_63 (b : ℕ) (hl : 57 ≤ b) (hh : b < 63) : block b = true := by
  by_cases hm : b < 60
  · exact cert_range_57_60 b (by omega) (by omega)
  · exact cert_range_60_63 b (by omega) (by omega)

private theorem cert_range_64_66 (b : ℕ) (hl : 64 ≤ b) (hh : b < 66) : block b = true := by
  by_cases hm : b < 65
  · have he : b = 64 := by omega
    rw [he]; exact block64
  · have he : b = 65 := by omega
    rw [he]; exact block65

private theorem cert_range_63_66 (b : ℕ) (hl : 63 ≤ b) (hh : b < 66) : block b = true := by
  by_cases hm : b < 64
  · have he : b = 63 := by omega
    rw [he]; exact block63
  · exact cert_range_64_66 b (by omega) (by omega)

private theorem cert_range_67_69 (b : ℕ) (hl : 67 ≤ b) (hh : b < 69) : block b = true := by
  by_cases hm : b < 68
  · have he : b = 67 := by omega
    rw [he]; exact block67
  · have he : b = 68 := by omega
    rw [he]; exact block68

private theorem cert_range_66_69 (b : ℕ) (hl : 66 ≤ b) (hh : b < 69) : block b = true := by
  by_cases hm : b < 67
  · have he : b = 66 := by omega
    rw [he]; exact block66
  · exact cert_range_67_69 b (by omega) (by omega)

private theorem cert_range_63_69 (b : ℕ) (hl : 63 ≤ b) (hh : b < 69) : block b = true := by
  by_cases hm : b < 66
  · exact cert_range_63_66 b (by omega) (by omega)
  · exact cert_range_66_69 b (by omega) (by omega)

private theorem cert_range_57_69 (b : ℕ) (hl : 57 ≤ b) (hh : b < 69) : block b = true := by
  by_cases hm : b < 63
  · exact cert_range_57_63 b (by omega) (by omega)
  · exact cert_range_63_69 b (by omega) (by omega)

private theorem cert_range_46_69 (b : ℕ) (hl : 46 ≤ b) (hh : b < 69) : block b = true := by
  by_cases hm : b < 57
  · exact cert_range_46_57 b (by omega) (by omega)
  · exact cert_range_57_69 b (by omega) (by omega)

private theorem cert_range_69_71 (b : ℕ) (hl : 69 ≤ b) (hh : b < 71) : block b = true := by
  by_cases hm : b < 70
  · have he : b = 69 := by omega
    rw [he]; exact block69
  · have he : b = 70 := by omega
    rw [he]; exact block70

private theorem cert_range_72_74 (b : ℕ) (hl : 72 ≤ b) (hh : b < 74) : block b = true := by
  by_cases hm : b < 73
  · have he : b = 72 := by omega
    rw [he]; exact block72
  · have he : b = 73 := by omega
    rw [he]; exact block73

private theorem cert_range_71_74 (b : ℕ) (hl : 71 ≤ b) (hh : b < 74) : block b = true := by
  by_cases hm : b < 72
  · have he : b = 71 := by omega
    rw [he]; exact block71
  · exact cert_range_72_74 b (by omega) (by omega)

private theorem cert_range_69_74 (b : ℕ) (hl : 69 ≤ b) (hh : b < 74) : block b = true := by
  by_cases hm : b < 71
  · exact cert_range_69_71 b (by omega) (by omega)
  · exact cert_range_71_74 b (by omega) (by omega)

private theorem cert_range_75_77 (b : ℕ) (hl : 75 ≤ b) (hh : b < 77) : block b = true := by
  by_cases hm : b < 76
  · have he : b = 75 := by omega
    rw [he]; exact block75
  · have he : b = 76 := by omega
    rw [he]; exact block76

private theorem cert_range_74_77 (b : ℕ) (hl : 74 ≤ b) (hh : b < 77) : block b = true := by
  by_cases hm : b < 75
  · have he : b = 74 := by omega
    rw [he]; exact block74
  · exact cert_range_75_77 b (by omega) (by omega)

private theorem cert_range_78_80 (b : ℕ) (hl : 78 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 79
  · have he : b = 78 := by omega
    rw [he]; exact block78
  · have he : b = 79 := by omega
    rw [he]; exact block79

private theorem cert_range_77_80 (b : ℕ) (hl : 77 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 78
  · have he : b = 77 := by omega
    rw [he]; exact block77
  · exact cert_range_78_80 b (by omega) (by omega)

private theorem cert_range_74_80 (b : ℕ) (hl : 74 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 77
  · exact cert_range_74_77 b (by omega) (by omega)
  · exact cert_range_77_80 b (by omega) (by omega)

private theorem cert_range_69_80 (b : ℕ) (hl : 69 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 74
  · exact cert_range_69_74 b (by omega) (by omega)
  · exact cert_range_74_80 b (by omega) (by omega)

private theorem cert_range_81_83 (b : ℕ) (hl : 81 ≤ b) (hh : b < 83) : block b = true := by
  by_cases hm : b < 82
  · have he : b = 81 := by omega
    rw [he]; exact block81
  · have he : b = 82 := by omega
    rw [he]; exact block82

private theorem cert_range_80_83 (b : ℕ) (hl : 80 ≤ b) (hh : b < 83) : block b = true := by
  by_cases hm : b < 81
  · have he : b = 80 := by omega
    rw [he]; exact block80
  · exact cert_range_81_83 b (by omega) (by omega)

private theorem cert_range_84_86 (b : ℕ) (hl : 84 ≤ b) (hh : b < 86) : block b = true := by
  by_cases hm : b < 85
  · have he : b = 84 := by omega
    rw [he]; exact block84
  · have he : b = 85 := by omega
    rw [he]; exact block85

private theorem cert_range_83_86 (b : ℕ) (hl : 83 ≤ b) (hh : b < 86) : block b = true := by
  by_cases hm : b < 84
  · have he : b = 83 := by omega
    rw [he]; exact block83
  · exact cert_range_84_86 b (by omega) (by omega)

private theorem cert_range_80_86 (b : ℕ) (hl : 80 ≤ b) (hh : b < 86) : block b = true := by
  by_cases hm : b < 83
  · exact cert_range_80_83 b (by omega) (by omega)
  · exact cert_range_83_86 b (by omega) (by omega)

private theorem cert_range_87_89 (b : ℕ) (hl : 87 ≤ b) (hh : b < 89) : block b = true := by
  by_cases hm : b < 88
  · have he : b = 87 := by omega
    rw [he]; exact block87
  · have he : b = 88 := by omega
    rw [he]; exact block88

private theorem cert_range_86_89 (b : ℕ) (hl : 86 ≤ b) (hh : b < 89) : block b = true := by
  by_cases hm : b < 87
  · have he : b = 86 := by omega
    rw [he]; exact block86
  · exact cert_range_87_89 b (by omega) (by omega)

private theorem cert_range_90_92 (b : ℕ) (hl : 90 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 91
  · have he : b = 90 := by omega
    rw [he]; exact block90
  · have he : b = 91 := by omega
    rw [he]; exact block91

private theorem cert_range_89_92 (b : ℕ) (hl : 89 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 90
  · have he : b = 89 := by omega
    rw [he]; exact block89
  · exact cert_range_90_92 b (by omega) (by omega)

private theorem cert_range_86_92 (b : ℕ) (hl : 86 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 89
  · exact cert_range_86_89 b (by omega) (by omega)
  · exact cert_range_89_92 b (by omega) (by omega)

private theorem cert_range_80_92 (b : ℕ) (hl : 80 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 86
  · exact cert_range_80_86 b (by omega) (by omega)
  · exact cert_range_86_92 b (by omega) (by omega)

private theorem cert_range_69_92 (b : ℕ) (hl : 69 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 80
  · exact cert_range_69_80 b (by omega) (by omega)
  · exact cert_range_80_92 b (by omega) (by omega)

private theorem cert_range_46_92 (b : ℕ) (hl : 46 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 69
  · exact cert_range_46_69 b (by omega) (by omega)
  · exact cert_range_69_92 b (by omega) (by omega)

private theorem cert_range_0_92 (b : ℕ) (hl : 0 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 46
  · exact cert_range_0_46 b (by omega) (by omega)
  · exact cert_range_46_92 b (by omega) (by omega)

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 92 := by have := i.isLt; change i.val < 1275 at this; omega
  have h : block (i.val/14) = true := cert_range_0_92 _ (Nat.zero_le _) hi
  apply List.all_eq_true.mp h
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val%14, ?_, ?_⟩
  · have hi := i.isLt; simp only [List.length_take,List.length_drop,List.length_finRange]; omega
  · apply Fin.ext
    simp only [List.getElem_take,List.getElem_drop,List.getElem_finRange]
    change i.val/14*14+i.val%14=i.val
    omega

private theorem edgeMass : (∑ a, codeMass 4 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 4 a) = 23*4 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 12).all (fun a => decide (codeMass 4 a = (codeWeights 4 a : ℚ)/(23*4 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 3
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*4 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*4 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 4 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 4 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel) checked, endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.PackedNode4
