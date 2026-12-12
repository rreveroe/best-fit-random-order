import BFAsymptotic.PackedNode5Shards.S00
import BFAsymptotic.PackedNode5Shards.S01
import BFAsymptotic.PackedNode5Shards.S02
import BFAsymptotic.PackedNode5Shards.S03
import BFAsymptotic.PackedNode5Shards.S04
import BFAsymptotic.PackedNode5Shards.S05
import BFAsymptotic.PackedNode5Shards.S06
import BFAsymptotic.PackedNode5Shards.S07
import BFAsymptotic.PackedNode5Shards.S08
import BFAsymptotic.PackedNode5Shards.S09
import BFAsymptotic.PackedNode5Shards.S10
import BFAsymptotic.PackedNode5Shards.S11
import BFAsymptotic.PackedNode5Shards.S12
import BFAsymptotic.PackedNode5Shards.S13
import BFAsymptotic.PackedNode5Shards.S14
import BFAsymptotic.PackedNode5Shards.S15
import BFAsymptotic.PackedNode5Shards.S16
import BFAsymptotic.PackedNode5Shards.S17
import BFAsymptotic.PackedNode5Shards.S18
import BFAsymptotic.PackedNode5Shards.S19
import BFAsymptotic.PackedNode5Shards.S20
import BFAsymptotic.PackedNode5Shards.S21
import BFAsymptotic.PackedNode5Shards.S22
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.PackedNode5
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000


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

private theorem cert_range_15_17 (b : ℕ) (hl : 15 ≤ b) (hh : b < 17) : block b = true := by
  by_cases hm : b < 16
  · have he : b = 15 := by omega
    rw [he]; exact block15
  · have he : b = 16 := by omega
    rw [he]; exact block16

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

private theorem cert_range_15_20 (b : ℕ) (hl : 15 ≤ b) (hh : b < 20) : block b = true := by
  by_cases hm : b < 17
  · exact cert_range_15_17 b (by omega) (by omega)
  · exact cert_range_17_20 b (by omega) (by omega)

private theorem cert_range_10_20 (b : ℕ) (hl : 10 ≤ b) (hh : b < 20) : block b = true := by
  by_cases hm : b < 15
  · exact cert_range_10_15 b (by omega) (by omega)
  · exact cert_range_15_20 b (by omega) (by omega)

private theorem cert_range_0_20 (b : ℕ) (hl : 0 ≤ b) (hh : b < 20) : block b = true := by
  by_cases hm : b < 10
  · exact cert_range_0_10 b (by omega) (by omega)
  · exact cert_range_10_20 b (by omega) (by omega)

private theorem cert_range_20_22 (b : ℕ) (hl : 20 ≤ b) (hh : b < 22) : block b = true := by
  by_cases hm : b < 21
  · have he : b = 20 := by omega
    rw [he]; exact block20
  · have he : b = 21 := by omega
    rw [he]; exact block21

private theorem cert_range_23_25 (b : ℕ) (hl : 23 ≤ b) (hh : b < 25) : block b = true := by
  by_cases hm : b < 24
  · have he : b = 23 := by omega
    rw [he]; exact block23
  · have he : b = 24 := by omega
    rw [he]; exact block24

private theorem cert_range_22_25 (b : ℕ) (hl : 22 ≤ b) (hh : b < 25) : block b = true := by
  by_cases hm : b < 23
  · have he : b = 22 := by omega
    rw [he]; exact block22
  · exact cert_range_23_25 b (by omega) (by omega)

private theorem cert_range_20_25 (b : ℕ) (hl : 20 ≤ b) (hh : b < 25) : block b = true := by
  by_cases hm : b < 22
  · exact cert_range_20_22 b (by omega) (by omega)
  · exact cert_range_22_25 b (by omega) (by omega)

private theorem cert_range_25_27 (b : ℕ) (hl : 25 ≤ b) (hh : b < 27) : block b = true := by
  by_cases hm : b < 26
  · have he : b = 25 := by omega
    rw [he]; exact block25
  · have he : b = 26 := by omega
    rw [he]; exact block26

private theorem cert_range_28_30 (b : ℕ) (hl : 28 ≤ b) (hh : b < 30) : block b = true := by
  by_cases hm : b < 29
  · have he : b = 28 := by omega
    rw [he]; exact block28
  · have he : b = 29 := by omega
    rw [he]; exact block29

private theorem cert_range_27_30 (b : ℕ) (hl : 27 ≤ b) (hh : b < 30) : block b = true := by
  by_cases hm : b < 28
  · have he : b = 27 := by omega
    rw [he]; exact block27
  · exact cert_range_28_30 b (by omega) (by omega)

private theorem cert_range_25_30 (b : ℕ) (hl : 25 ≤ b) (hh : b < 30) : block b = true := by
  by_cases hm : b < 27
  · exact cert_range_25_27 b (by omega) (by omega)
  · exact cert_range_27_30 b (by omega) (by omega)

private theorem cert_range_20_30 (b : ℕ) (hl : 20 ≤ b) (hh : b < 30) : block b = true := by
  by_cases hm : b < 25
  · exact cert_range_20_25 b (by omega) (by omega)
  · exact cert_range_25_30 b (by omega) (by omega)

private theorem cert_range_30_32 (b : ℕ) (hl : 30 ≤ b) (hh : b < 32) : block b = true := by
  by_cases hm : b < 31
  · have he : b = 30 := by omega
    rw [he]; exact block30
  · have he : b = 31 := by omega
    rw [he]; exact block31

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

private theorem cert_range_30_35 (b : ℕ) (hl : 30 ≤ b) (hh : b < 35) : block b = true := by
  by_cases hm : b < 32
  · exact cert_range_30_32 b (by omega) (by omega)
  · exact cert_range_32_35 b (by omega) (by omega)

private theorem cert_range_35_37 (b : ℕ) (hl : 35 ≤ b) (hh : b < 37) : block b = true := by
  by_cases hm : b < 36
  · have he : b = 35 := by omega
    rw [he]; exact block35
  · have he : b = 36 := by omega
    rw [he]; exact block36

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

private theorem cert_range_35_40 (b : ℕ) (hl : 35 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 37
  · exact cert_range_35_37 b (by omega) (by omega)
  · exact cert_range_37_40 b (by omega) (by omega)

private theorem cert_range_30_40 (b : ℕ) (hl : 30 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 35
  · exact cert_range_30_35 b (by omega) (by omega)
  · exact cert_range_35_40 b (by omega) (by omega)

private theorem cert_range_20_40 (b : ℕ) (hl : 20 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 30
  · exact cert_range_20_30 b (by omega) (by omega)
  · exact cert_range_30_40 b (by omega) (by omega)

private theorem cert_range_0_40 (b : ℕ) (hl : 0 ≤ b) (hh : b < 40) : block b = true := by
  by_cases hm : b < 20
  · exact cert_range_0_20 b (by omega) (by omega)
  · exact cert_range_20_40 b (by omega) (by omega)

private theorem cert_range_40_42 (b : ℕ) (hl : 40 ≤ b) (hh : b < 42) : block b = true := by
  by_cases hm : b < 41
  · have he : b = 40 := by omega
    rw [he]; exact block40
  · have he : b = 41 := by omega
    rw [he]; exact block41

private theorem cert_range_43_45 (b : ℕ) (hl : 43 ≤ b) (hh : b < 45) : block b = true := by
  by_cases hm : b < 44
  · have he : b = 43 := by omega
    rw [he]; exact block43
  · have he : b = 44 := by omega
    rw [he]; exact block44

private theorem cert_range_42_45 (b : ℕ) (hl : 42 ≤ b) (hh : b < 45) : block b = true := by
  by_cases hm : b < 43
  · have he : b = 42 := by omega
    rw [he]; exact block42
  · exact cert_range_43_45 b (by omega) (by omega)

private theorem cert_range_40_45 (b : ℕ) (hl : 40 ≤ b) (hh : b < 45) : block b = true := by
  by_cases hm : b < 42
  · exact cert_range_40_42 b (by omega) (by omega)
  · exact cert_range_42_45 b (by omega) (by omega)

private theorem cert_range_45_47 (b : ℕ) (hl : 45 ≤ b) (hh : b < 47) : block b = true := by
  by_cases hm : b < 46
  · have he : b = 45 := by omega
    rw [he]; exact block45
  · have he : b = 46 := by omega
    rw [he]; exact block46

private theorem cert_range_48_50 (b : ℕ) (hl : 48 ≤ b) (hh : b < 50) : block b = true := by
  by_cases hm : b < 49
  · have he : b = 48 := by omega
    rw [he]; exact block48
  · have he : b = 49 := by omega
    rw [he]; exact block49

private theorem cert_range_47_50 (b : ℕ) (hl : 47 ≤ b) (hh : b < 50) : block b = true := by
  by_cases hm : b < 48
  · have he : b = 47 := by omega
    rw [he]; exact block47
  · exact cert_range_48_50 b (by omega) (by omega)

private theorem cert_range_45_50 (b : ℕ) (hl : 45 ≤ b) (hh : b < 50) : block b = true := by
  by_cases hm : b < 47
  · exact cert_range_45_47 b (by omega) (by omega)
  · exact cert_range_47_50 b (by omega) (by omega)

private theorem cert_range_40_50 (b : ℕ) (hl : 40 ≤ b) (hh : b < 50) : block b = true := by
  by_cases hm : b < 45
  · exact cert_range_40_45 b (by omega) (by omega)
  · exact cert_range_45_50 b (by omega) (by omega)

private theorem cert_range_50_52 (b : ℕ) (hl : 50 ≤ b) (hh : b < 52) : block b = true := by
  by_cases hm : b < 51
  · have he : b = 50 := by omega
    rw [he]; exact block50
  · have he : b = 51 := by omega
    rw [he]; exact block51

private theorem cert_range_53_55 (b : ℕ) (hl : 53 ≤ b) (hh : b < 55) : block b = true := by
  by_cases hm : b < 54
  · have he : b = 53 := by omega
    rw [he]; exact block53
  · have he : b = 54 := by omega
    rw [he]; exact block54

private theorem cert_range_52_55 (b : ℕ) (hl : 52 ≤ b) (hh : b < 55) : block b = true := by
  by_cases hm : b < 53
  · have he : b = 52 := by omega
    rw [he]; exact block52
  · exact cert_range_53_55 b (by omega) (by omega)

private theorem cert_range_50_55 (b : ℕ) (hl : 50 ≤ b) (hh : b < 55) : block b = true := by
  by_cases hm : b < 52
  · exact cert_range_50_52 b (by omega) (by omega)
  · exact cert_range_52_55 b (by omega) (by omega)

private theorem cert_range_55_57 (b : ℕ) (hl : 55 ≤ b) (hh : b < 57) : block b = true := by
  by_cases hm : b < 56
  · have he : b = 55 := by omega
    rw [he]; exact block55
  · have he : b = 56 := by omega
    rw [he]; exact block56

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

private theorem cert_range_55_60 (b : ℕ) (hl : 55 ≤ b) (hh : b < 60) : block b = true := by
  by_cases hm : b < 57
  · exact cert_range_55_57 b (by omega) (by omega)
  · exact cert_range_57_60 b (by omega) (by omega)

private theorem cert_range_50_60 (b : ℕ) (hl : 50 ≤ b) (hh : b < 60) : block b = true := by
  by_cases hm : b < 55
  · exact cert_range_50_55 b (by omega) (by omega)
  · exact cert_range_55_60 b (by omega) (by omega)

private theorem cert_range_40_60 (b : ℕ) (hl : 40 ≤ b) (hh : b < 60) : block b = true := by
  by_cases hm : b < 50
  · exact cert_range_40_50 b (by omega) (by omega)
  · exact cert_range_50_60 b (by omega) (by omega)

private theorem cert_range_60_62 (b : ℕ) (hl : 60 ≤ b) (hh : b < 62) : block b = true := by
  by_cases hm : b < 61
  · have he : b = 60 := by omega
    rw [he]; exact block60
  · have he : b = 61 := by omega
    rw [he]; exact block61

private theorem cert_range_63_65 (b : ℕ) (hl : 63 ≤ b) (hh : b < 65) : block b = true := by
  by_cases hm : b < 64
  · have he : b = 63 := by omega
    rw [he]; exact block63
  · have he : b = 64 := by omega
    rw [he]; exact block64

private theorem cert_range_62_65 (b : ℕ) (hl : 62 ≤ b) (hh : b < 65) : block b = true := by
  by_cases hm : b < 63
  · have he : b = 62 := by omega
    rw [he]; exact block62
  · exact cert_range_63_65 b (by omega) (by omega)

private theorem cert_range_60_65 (b : ℕ) (hl : 60 ≤ b) (hh : b < 65) : block b = true := by
  by_cases hm : b < 62
  · exact cert_range_60_62 b (by omega) (by omega)
  · exact cert_range_62_65 b (by omega) (by omega)

private theorem cert_range_65_67 (b : ℕ) (hl : 65 ≤ b) (hh : b < 67) : block b = true := by
  by_cases hm : b < 66
  · have he : b = 65 := by omega
    rw [he]; exact block65
  · have he : b = 66 := by omega
    rw [he]; exact block66

private theorem cert_range_68_70 (b : ℕ) (hl : 68 ≤ b) (hh : b < 70) : block b = true := by
  by_cases hm : b < 69
  · have he : b = 68 := by omega
    rw [he]; exact block68
  · have he : b = 69 := by omega
    rw [he]; exact block69

private theorem cert_range_67_70 (b : ℕ) (hl : 67 ≤ b) (hh : b < 70) : block b = true := by
  by_cases hm : b < 68
  · have he : b = 67 := by omega
    rw [he]; exact block67
  · exact cert_range_68_70 b (by omega) (by omega)

private theorem cert_range_65_70 (b : ℕ) (hl : 65 ≤ b) (hh : b < 70) : block b = true := by
  by_cases hm : b < 67
  · exact cert_range_65_67 b (by omega) (by omega)
  · exact cert_range_67_70 b (by omega) (by omega)

private theorem cert_range_60_70 (b : ℕ) (hl : 60 ≤ b) (hh : b < 70) : block b = true := by
  by_cases hm : b < 65
  · exact cert_range_60_65 b (by omega) (by omega)
  · exact cert_range_65_70 b (by omega) (by omega)

private theorem cert_range_70_72 (b : ℕ) (hl : 70 ≤ b) (hh : b < 72) : block b = true := by
  by_cases hm : b < 71
  · have he : b = 70 := by omega
    rw [he]; exact block70
  · have he : b = 71 := by omega
    rw [he]; exact block71

private theorem cert_range_73_75 (b : ℕ) (hl : 73 ≤ b) (hh : b < 75) : block b = true := by
  by_cases hm : b < 74
  · have he : b = 73 := by omega
    rw [he]; exact block73
  · have he : b = 74 := by omega
    rw [he]; exact block74

private theorem cert_range_72_75 (b : ℕ) (hl : 72 ≤ b) (hh : b < 75) : block b = true := by
  by_cases hm : b < 73
  · have he : b = 72 := by omega
    rw [he]; exact block72
  · exact cert_range_73_75 b (by omega) (by omega)

private theorem cert_range_70_75 (b : ℕ) (hl : 70 ≤ b) (hh : b < 75) : block b = true := by
  by_cases hm : b < 72
  · exact cert_range_70_72 b (by omega) (by omega)
  · exact cert_range_72_75 b (by omega) (by omega)

private theorem cert_range_75_77 (b : ℕ) (hl : 75 ≤ b) (hh : b < 77) : block b = true := by
  by_cases hm : b < 76
  · have he : b = 75 := by omega
    rw [he]; exact block75
  · have he : b = 76 := by omega
    rw [he]; exact block76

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

private theorem cert_range_75_80 (b : ℕ) (hl : 75 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 77
  · exact cert_range_75_77 b (by omega) (by omega)
  · exact cert_range_77_80 b (by omega) (by omega)

private theorem cert_range_70_80 (b : ℕ) (hl : 70 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 75
  · exact cert_range_70_75 b (by omega) (by omega)
  · exact cert_range_75_80 b (by omega) (by omega)

private theorem cert_range_60_80 (b : ℕ) (hl : 60 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 70
  · exact cert_range_60_70 b (by omega) (by omega)
  · exact cert_range_70_80 b (by omega) (by omega)

private theorem cert_range_40_80 (b : ℕ) (hl : 40 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 60
  · exact cert_range_40_60 b (by omega) (by omega)
  · exact cert_range_60_80 b (by omega) (by omega)

private theorem cert_range_0_80 (b : ℕ) (hl : 0 ≤ b) (hh : b < 80) : block b = true := by
  by_cases hm : b < 40
  · exact cert_range_0_40 b (by omega) (by omega)
  · exact cert_range_40_80 b (by omega) (by omega)

private theorem cert_range_80_82 (b : ℕ) (hl : 80 ≤ b) (hh : b < 82) : block b = true := by
  by_cases hm : b < 81
  · have he : b = 80 := by omega
    rw [he]; exact block80
  · have he : b = 81 := by omega
    rw [he]; exact block81

private theorem cert_range_83_85 (b : ℕ) (hl : 83 ≤ b) (hh : b < 85) : block b = true := by
  by_cases hm : b < 84
  · have he : b = 83 := by omega
    rw [he]; exact block83
  · have he : b = 84 := by omega
    rw [he]; exact block84

private theorem cert_range_82_85 (b : ℕ) (hl : 82 ≤ b) (hh : b < 85) : block b = true := by
  by_cases hm : b < 83
  · have he : b = 82 := by omega
    rw [he]; exact block82
  · exact cert_range_83_85 b (by omega) (by omega)

private theorem cert_range_80_85 (b : ℕ) (hl : 80 ≤ b) (hh : b < 85) : block b = true := by
  by_cases hm : b < 82
  · exact cert_range_80_82 b (by omega) (by omega)
  · exact cert_range_82_85 b (by omega) (by omega)

private theorem cert_range_85_87 (b : ℕ) (hl : 85 ≤ b) (hh : b < 87) : block b = true := by
  by_cases hm : b < 86
  · have he : b = 85 := by omega
    rw [he]; exact block85
  · have he : b = 86 := by omega
    rw [he]; exact block86

private theorem cert_range_88_90 (b : ℕ) (hl : 88 ≤ b) (hh : b < 90) : block b = true := by
  by_cases hm : b < 89
  · have he : b = 88 := by omega
    rw [he]; exact block88
  · have he : b = 89 := by omega
    rw [he]; exact block89

private theorem cert_range_87_90 (b : ℕ) (hl : 87 ≤ b) (hh : b < 90) : block b = true := by
  by_cases hm : b < 88
  · have he : b = 87 := by omega
    rw [he]; exact block87
  · exact cert_range_88_90 b (by omega) (by omega)

private theorem cert_range_85_90 (b : ℕ) (hl : 85 ≤ b) (hh : b < 90) : block b = true := by
  by_cases hm : b < 87
  · exact cert_range_85_87 b (by omega) (by omega)
  · exact cert_range_87_90 b (by omega) (by omega)

private theorem cert_range_80_90 (b : ℕ) (hl : 80 ≤ b) (hh : b < 90) : block b = true := by
  by_cases hm : b < 85
  · exact cert_range_80_85 b (by omega) (by omega)
  · exact cert_range_85_90 b (by omega) (by omega)

private theorem cert_range_90_92 (b : ℕ) (hl : 90 ≤ b) (hh : b < 92) : block b = true := by
  by_cases hm : b < 91
  · have he : b = 90 := by omega
    rw [he]; exact block90
  · have he : b = 91 := by omega
    rw [he]; exact block91

private theorem cert_range_93_95 (b : ℕ) (hl : 93 ≤ b) (hh : b < 95) : block b = true := by
  by_cases hm : b < 94
  · have he : b = 93 := by omega
    rw [he]; exact block93
  · have he : b = 94 := by omega
    rw [he]; exact block94

private theorem cert_range_92_95 (b : ℕ) (hl : 92 ≤ b) (hh : b < 95) : block b = true := by
  by_cases hm : b < 93
  · have he : b = 92 := by omega
    rw [he]; exact block92
  · exact cert_range_93_95 b (by omega) (by omega)

private theorem cert_range_90_95 (b : ℕ) (hl : 90 ≤ b) (hh : b < 95) : block b = true := by
  by_cases hm : b < 92
  · exact cert_range_90_92 b (by omega) (by omega)
  · exact cert_range_92_95 b (by omega) (by omega)

private theorem cert_range_95_97 (b : ℕ) (hl : 95 ≤ b) (hh : b < 97) : block b = true := by
  by_cases hm : b < 96
  · have he : b = 95 := by omega
    rw [he]; exact block95
  · have he : b = 96 := by omega
    rw [he]; exact block96

private theorem cert_range_98_100 (b : ℕ) (hl : 98 ≤ b) (hh : b < 100) : block b = true := by
  by_cases hm : b < 99
  · have he : b = 98 := by omega
    rw [he]; exact block98
  · have he : b = 99 := by omega
    rw [he]; exact block99

private theorem cert_range_97_100 (b : ℕ) (hl : 97 ≤ b) (hh : b < 100) : block b = true := by
  by_cases hm : b < 98
  · have he : b = 97 := by omega
    rw [he]; exact block97
  · exact cert_range_98_100 b (by omega) (by omega)

private theorem cert_range_95_100 (b : ℕ) (hl : 95 ≤ b) (hh : b < 100) : block b = true := by
  by_cases hm : b < 97
  · exact cert_range_95_97 b (by omega) (by omega)
  · exact cert_range_97_100 b (by omega) (by omega)

private theorem cert_range_90_100 (b : ℕ) (hl : 90 ≤ b) (hh : b < 100) : block b = true := by
  by_cases hm : b < 95
  · exact cert_range_90_95 b (by omega) (by omega)
  · exact cert_range_95_100 b (by omega) (by omega)

private theorem cert_range_80_100 (b : ℕ) (hl : 80 ≤ b) (hh : b < 100) : block b = true := by
  by_cases hm : b < 90
  · exact cert_range_80_90 b (by omega) (by omega)
  · exact cert_range_90_100 b (by omega) (by omega)

private theorem cert_range_100_102 (b : ℕ) (hl : 100 ≤ b) (hh : b < 102) : block b = true := by
  by_cases hm : b < 101
  · have he : b = 100 := by omega
    rw [he]; exact block100
  · have he : b = 101 := by omega
    rw [he]; exact block101

private theorem cert_range_103_105 (b : ℕ) (hl : 103 ≤ b) (hh : b < 105) : block b = true := by
  by_cases hm : b < 104
  · have he : b = 103 := by omega
    rw [he]; exact block103
  · have he : b = 104 := by omega
    rw [he]; exact block104

private theorem cert_range_102_105 (b : ℕ) (hl : 102 ≤ b) (hh : b < 105) : block b = true := by
  by_cases hm : b < 103
  · have he : b = 102 := by omega
    rw [he]; exact block102
  · exact cert_range_103_105 b (by omega) (by omega)

private theorem cert_range_100_105 (b : ℕ) (hl : 100 ≤ b) (hh : b < 105) : block b = true := by
  by_cases hm : b < 102
  · exact cert_range_100_102 b (by omega) (by omega)
  · exact cert_range_102_105 b (by omega) (by omega)

private theorem cert_range_105_107 (b : ℕ) (hl : 105 ≤ b) (hh : b < 107) : block b = true := by
  by_cases hm : b < 106
  · have he : b = 105 := by omega
    rw [he]; exact block105
  · have he : b = 106 := by omega
    rw [he]; exact block106

private theorem cert_range_108_110 (b : ℕ) (hl : 108 ≤ b) (hh : b < 110) : block b = true := by
  by_cases hm : b < 109
  · have he : b = 108 := by omega
    rw [he]; exact block108
  · have he : b = 109 := by omega
    rw [he]; exact block109

private theorem cert_range_107_110 (b : ℕ) (hl : 107 ≤ b) (hh : b < 110) : block b = true := by
  by_cases hm : b < 108
  · have he : b = 107 := by omega
    rw [he]; exact block107
  · exact cert_range_108_110 b (by omega) (by omega)

private theorem cert_range_105_110 (b : ℕ) (hl : 105 ≤ b) (hh : b < 110) : block b = true := by
  by_cases hm : b < 107
  · exact cert_range_105_107 b (by omega) (by omega)
  · exact cert_range_107_110 b (by omega) (by omega)

private theorem cert_range_100_110 (b : ℕ) (hl : 100 ≤ b) (hh : b < 110) : block b = true := by
  by_cases hm : b < 105
  · exact cert_range_100_105 b (by omega) (by omega)
  · exact cert_range_105_110 b (by omega) (by omega)

private theorem cert_range_110_112 (b : ℕ) (hl : 110 ≤ b) (hh : b < 112) : block b = true := by
  by_cases hm : b < 111
  · have he : b = 110 := by omega
    rw [he]; exact block110
  · have he : b = 111 := by omega
    rw [he]; exact block111

private theorem cert_range_113_115 (b : ℕ) (hl : 113 ≤ b) (hh : b < 115) : block b = true := by
  by_cases hm : b < 114
  · have he : b = 113 := by omega
    rw [he]; exact block113
  · have he : b = 114 := by omega
    rw [he]; exact block114

private theorem cert_range_112_115 (b : ℕ) (hl : 112 ≤ b) (hh : b < 115) : block b = true := by
  by_cases hm : b < 113
  · have he : b = 112 := by omega
    rw [he]; exact block112
  · exact cert_range_113_115 b (by omega) (by omega)

private theorem cert_range_110_115 (b : ℕ) (hl : 110 ≤ b) (hh : b < 115) : block b = true := by
  by_cases hm : b < 112
  · exact cert_range_110_112 b (by omega) (by omega)
  · exact cert_range_112_115 b (by omega) (by omega)

private theorem cert_range_115_117 (b : ℕ) (hl : 115 ≤ b) (hh : b < 117) : block b = true := by
  by_cases hm : b < 116
  · have he : b = 115 := by omega
    rw [he]; exact block115
  · have he : b = 116 := by omega
    rw [he]; exact block116

private theorem cert_range_118_120 (b : ℕ) (hl : 118 ≤ b) (hh : b < 120) : block b = true := by
  by_cases hm : b < 119
  · have he : b = 118 := by omega
    rw [he]; exact block118
  · have he : b = 119 := by omega
    rw [he]; exact block119

private theorem cert_range_117_120 (b : ℕ) (hl : 117 ≤ b) (hh : b < 120) : block b = true := by
  by_cases hm : b < 118
  · have he : b = 117 := by omega
    rw [he]; exact block117
  · exact cert_range_118_120 b (by omega) (by omega)

private theorem cert_range_115_120 (b : ℕ) (hl : 115 ≤ b) (hh : b < 120) : block b = true := by
  by_cases hm : b < 117
  · exact cert_range_115_117 b (by omega) (by omega)
  · exact cert_range_117_120 b (by omega) (by omega)

private theorem cert_range_110_120 (b : ℕ) (hl : 110 ≤ b) (hh : b < 120) : block b = true := by
  by_cases hm : b < 115
  · exact cert_range_110_115 b (by omega) (by omega)
  · exact cert_range_115_120 b (by omega) (by omega)

private theorem cert_range_100_120 (b : ℕ) (hl : 100 ≤ b) (hh : b < 120) : block b = true := by
  by_cases hm : b < 110
  · exact cert_range_100_110 b (by omega) (by omega)
  · exact cert_range_110_120 b (by omega) (by omega)

private theorem cert_range_80_120 (b : ℕ) (hl : 80 ≤ b) (hh : b < 120) : block b = true := by
  by_cases hm : b < 100
  · exact cert_range_80_100 b (by omega) (by omega)
  · exact cert_range_100_120 b (by omega) (by omega)

private theorem cert_range_120_122 (b : ℕ) (hl : 120 ≤ b) (hh : b < 122) : block b = true := by
  by_cases hm : b < 121
  · have he : b = 120 := by omega
    rw [he]; exact block120
  · have he : b = 121 := by omega
    rw [he]; exact block121

private theorem cert_range_123_125 (b : ℕ) (hl : 123 ≤ b) (hh : b < 125) : block b = true := by
  by_cases hm : b < 124
  · have he : b = 123 := by omega
    rw [he]; exact block123
  · have he : b = 124 := by omega
    rw [he]; exact block124

private theorem cert_range_122_125 (b : ℕ) (hl : 122 ≤ b) (hh : b < 125) : block b = true := by
  by_cases hm : b < 123
  · have he : b = 122 := by omega
    rw [he]; exact block122
  · exact cert_range_123_125 b (by omega) (by omega)

private theorem cert_range_120_125 (b : ℕ) (hl : 120 ≤ b) (hh : b < 125) : block b = true := by
  by_cases hm : b < 122
  · exact cert_range_120_122 b (by omega) (by omega)
  · exact cert_range_122_125 b (by omega) (by omega)

private theorem cert_range_125_127 (b : ℕ) (hl : 125 ≤ b) (hh : b < 127) : block b = true := by
  by_cases hm : b < 126
  · have he : b = 125 := by omega
    rw [he]; exact block125
  · have he : b = 126 := by omega
    rw [he]; exact block126

private theorem cert_range_128_130 (b : ℕ) (hl : 128 ≤ b) (hh : b < 130) : block b = true := by
  by_cases hm : b < 129
  · have he : b = 128 := by omega
    rw [he]; exact block128
  · have he : b = 129 := by omega
    rw [he]; exact block129

private theorem cert_range_127_130 (b : ℕ) (hl : 127 ≤ b) (hh : b < 130) : block b = true := by
  by_cases hm : b < 128
  · have he : b = 127 := by omega
    rw [he]; exact block127
  · exact cert_range_128_130 b (by omega) (by omega)

private theorem cert_range_125_130 (b : ℕ) (hl : 125 ≤ b) (hh : b < 130) : block b = true := by
  by_cases hm : b < 127
  · exact cert_range_125_127 b (by omega) (by omega)
  · exact cert_range_127_130 b (by omega) (by omega)

private theorem cert_range_120_130 (b : ℕ) (hl : 120 ≤ b) (hh : b < 130) : block b = true := by
  by_cases hm : b < 125
  · exact cert_range_120_125 b (by omega) (by omega)
  · exact cert_range_125_130 b (by omega) (by omega)

private theorem cert_range_130_132 (b : ℕ) (hl : 130 ≤ b) (hh : b < 132) : block b = true := by
  by_cases hm : b < 131
  · have he : b = 130 := by omega
    rw [he]; exact block130
  · have he : b = 131 := by omega
    rw [he]; exact block131

private theorem cert_range_133_135 (b : ℕ) (hl : 133 ≤ b) (hh : b < 135) : block b = true := by
  by_cases hm : b < 134
  · have he : b = 133 := by omega
    rw [he]; exact block133
  · have he : b = 134 := by omega
    rw [he]; exact block134

private theorem cert_range_132_135 (b : ℕ) (hl : 132 ≤ b) (hh : b < 135) : block b = true := by
  by_cases hm : b < 133
  · have he : b = 132 := by omega
    rw [he]; exact block132
  · exact cert_range_133_135 b (by omega) (by omega)

private theorem cert_range_130_135 (b : ℕ) (hl : 130 ≤ b) (hh : b < 135) : block b = true := by
  by_cases hm : b < 132
  · exact cert_range_130_132 b (by omega) (by omega)
  · exact cert_range_132_135 b (by omega) (by omega)

private theorem cert_range_135_137 (b : ℕ) (hl : 135 ≤ b) (hh : b < 137) : block b = true := by
  by_cases hm : b < 136
  · have he : b = 135 := by omega
    rw [he]; exact block135
  · have he : b = 136 := by omega
    rw [he]; exact block136

private theorem cert_range_138_140 (b : ℕ) (hl : 138 ≤ b) (hh : b < 140) : block b = true := by
  by_cases hm : b < 139
  · have he : b = 138 := by omega
    rw [he]; exact block138
  · have he : b = 139 := by omega
    rw [he]; exact block139

private theorem cert_range_137_140 (b : ℕ) (hl : 137 ≤ b) (hh : b < 140) : block b = true := by
  by_cases hm : b < 138
  · have he : b = 137 := by omega
    rw [he]; exact block137
  · exact cert_range_138_140 b (by omega) (by omega)

private theorem cert_range_135_140 (b : ℕ) (hl : 135 ≤ b) (hh : b < 140) : block b = true := by
  by_cases hm : b < 137
  · exact cert_range_135_137 b (by omega) (by omega)
  · exact cert_range_137_140 b (by omega) (by omega)

private theorem cert_range_130_140 (b : ℕ) (hl : 130 ≤ b) (hh : b < 140) : block b = true := by
  by_cases hm : b < 135
  · exact cert_range_130_135 b (by omega) (by omega)
  · exact cert_range_135_140 b (by omega) (by omega)

private theorem cert_range_120_140 (b : ℕ) (hl : 120 ≤ b) (hh : b < 140) : block b = true := by
  by_cases hm : b < 130
  · exact cert_range_120_130 b (by omega) (by omega)
  · exact cert_range_130_140 b (by omega) (by omega)

private theorem cert_range_140_142 (b : ℕ) (hl : 140 ≤ b) (hh : b < 142) : block b = true := by
  by_cases hm : b < 141
  · have he : b = 140 := by omega
    rw [he]; exact block140
  · have he : b = 141 := by omega
    rw [he]; exact block141

private theorem cert_range_143_145 (b : ℕ) (hl : 143 ≤ b) (hh : b < 145) : block b = true := by
  by_cases hm : b < 144
  · have he : b = 143 := by omega
    rw [he]; exact block143
  · have he : b = 144 := by omega
    rw [he]; exact block144

private theorem cert_range_142_145 (b : ℕ) (hl : 142 ≤ b) (hh : b < 145) : block b = true := by
  by_cases hm : b < 143
  · have he : b = 142 := by omega
    rw [he]; exact block142
  · exact cert_range_143_145 b (by omega) (by omega)

private theorem cert_range_140_145 (b : ℕ) (hl : 140 ≤ b) (hh : b < 145) : block b = true := by
  by_cases hm : b < 142
  · exact cert_range_140_142 b (by omega) (by omega)
  · exact cert_range_142_145 b (by omega) (by omega)

private theorem cert_range_145_147 (b : ℕ) (hl : 145 ≤ b) (hh : b < 147) : block b = true := by
  by_cases hm : b < 146
  · have he : b = 145 := by omega
    rw [he]; exact block145
  · have he : b = 146 := by omega
    rw [he]; exact block146

private theorem cert_range_148_150 (b : ℕ) (hl : 148 ≤ b) (hh : b < 150) : block b = true := by
  by_cases hm : b < 149
  · have he : b = 148 := by omega
    rw [he]; exact block148
  · have he : b = 149 := by omega
    rw [he]; exact block149

private theorem cert_range_147_150 (b : ℕ) (hl : 147 ≤ b) (hh : b < 150) : block b = true := by
  by_cases hm : b < 148
  · have he : b = 147 := by omega
    rw [he]; exact block147
  · exact cert_range_148_150 b (by omega) (by omega)

private theorem cert_range_145_150 (b : ℕ) (hl : 145 ≤ b) (hh : b < 150) : block b = true := by
  by_cases hm : b < 147
  · exact cert_range_145_147 b (by omega) (by omega)
  · exact cert_range_147_150 b (by omega) (by omega)

private theorem cert_range_140_150 (b : ℕ) (hl : 140 ≤ b) (hh : b < 150) : block b = true := by
  by_cases hm : b < 145
  · exact cert_range_140_145 b (by omega) (by omega)
  · exact cert_range_145_150 b (by omega) (by omega)

private theorem cert_range_150_152 (b : ℕ) (hl : 150 ≤ b) (hh : b < 152) : block b = true := by
  by_cases hm : b < 151
  · have he : b = 150 := by omega
    rw [he]; exact block150
  · have he : b = 151 := by omega
    rw [he]; exact block151

private theorem cert_range_153_155 (b : ℕ) (hl : 153 ≤ b) (hh : b < 155) : block b = true := by
  by_cases hm : b < 154
  · have he : b = 153 := by omega
    rw [he]; exact block153
  · have he : b = 154 := by omega
    rw [he]; exact block154

private theorem cert_range_152_155 (b : ℕ) (hl : 152 ≤ b) (hh : b < 155) : block b = true := by
  by_cases hm : b < 153
  · have he : b = 152 := by omega
    rw [he]; exact block152
  · exact cert_range_153_155 b (by omega) (by omega)

private theorem cert_range_150_155 (b : ℕ) (hl : 150 ≤ b) (hh : b < 155) : block b = true := by
  by_cases hm : b < 152
  · exact cert_range_150_152 b (by omega) (by omega)
  · exact cert_range_152_155 b (by omega) (by omega)

private theorem cert_range_156_158 (b : ℕ) (hl : 156 ≤ b) (hh : b < 158) : block b = true := by
  by_cases hm : b < 157
  · have he : b = 156 := by omega
    rw [he]; exact block156
  · have he : b = 157 := by omega
    rw [he]; exact block157

private theorem cert_range_155_158 (b : ℕ) (hl : 155 ≤ b) (hh : b < 158) : block b = true := by
  by_cases hm : b < 156
  · have he : b = 155 := by omega
    rw [he]; exact block155
  · exact cert_range_156_158 b (by omega) (by omega)

private theorem cert_range_159_161 (b : ℕ) (hl : 159 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 160
  · have he : b = 159 := by omega
    rw [he]; exact block159
  · have he : b = 160 := by omega
    rw [he]; exact block160

private theorem cert_range_158_161 (b : ℕ) (hl : 158 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 159
  · have he : b = 158 := by omega
    rw [he]; exact block158
  · exact cert_range_159_161 b (by omega) (by omega)

private theorem cert_range_155_161 (b : ℕ) (hl : 155 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 158
  · exact cert_range_155_158 b (by omega) (by omega)
  · exact cert_range_158_161 b (by omega) (by omega)

private theorem cert_range_150_161 (b : ℕ) (hl : 150 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 155
  · exact cert_range_150_155 b (by omega) (by omega)
  · exact cert_range_155_161 b (by omega) (by omega)

private theorem cert_range_140_161 (b : ℕ) (hl : 140 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 150
  · exact cert_range_140_150 b (by omega) (by omega)
  · exact cert_range_150_161 b (by omega) (by omega)

private theorem cert_range_120_161 (b : ℕ) (hl : 120 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 140
  · exact cert_range_120_140 b (by omega) (by omega)
  · exact cert_range_140_161 b (by omega) (by omega)

private theorem cert_range_80_161 (b : ℕ) (hl : 80 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 120
  · exact cert_range_80_120 b (by omega) (by omega)
  · exact cert_range_120_161 b (by omega) (by omega)

private theorem cert_range_0_161 (b : ℕ) (hl : 0 ≤ b) (hh : b < 161) : block b = true := by
  by_cases hm : b < 80
  · exact cert_range_0_80 b (by omega) (by omega)
  · exact cert_range_80_161 b (by omega) (by omega)

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 161 := by have := i.isLt; change i.val < 2254 at this; omega
  have h : block (i.val/14) = true := cert_range_0_161 _ (Nat.zero_le _) hi
  apply List.all_eq_true.mp h
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val%14, ?_, ?_⟩
  · have hi := i.isLt; simp only [List.length_take,List.length_drop,List.length_finRange]; omega
  · apply Fin.ext
    simp only [List.getElem_take,List.getElem_drop,List.getElem_finRange]
    change i.val/14*14+i.val%14=i.val
    omega

private theorem edgeMass : (∑ a, codeMass 5 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 5 a) = 23*5 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 14).all (fun a => decide (codeMass 5 a = (codeWeights 5 a : ℚ)/(23*5 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 4
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*5 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*5 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 5 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 5 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel) checked, endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.PackedNode5
