import BFAsymptotic.CachedNode8Shards.S000
import BFAsymptotic.CachedNode8Shards.S001
import BFAsymptotic.CachedNode8Shards.S002
import BFAsymptotic.CachedNode8Shards.S003
import BFAsymptotic.CachedNode8Shards.S004
import BFAsymptotic.CachedNode8Shards.S005
import BFAsymptotic.CachedNode8Shards.S006
import BFAsymptotic.CachedNode8Shards.S007
import BFAsymptotic.CachedNode8Shards.S008
import BFAsymptotic.CachedNode8Shards.S009
import BFAsymptotic.CachedNode8Shards.S010
import BFAsymptotic.CachedNode8Shards.S011
import BFAsymptotic.CachedNode8Shards.S012
import BFAsymptotic.CachedNode8Shards.S013
import BFAsymptotic.CachedNode8Shards.S014
import BFAsymptotic.CachedNode8Shards.S015
import BFAsymptotic.CachedNode8Shards.S016
import BFAsymptotic.CachedNode8Shards.S017
import BFAsymptotic.CachedNode8Shards.S018
import BFAsymptotic.CachedNode8Shards.S019
import BFAsymptotic.CachedNode8Shards.S020
import BFAsymptotic.CachedNode8Shards.S021
import BFAsymptotic.CachedNode8Shards.S022
import BFAsymptotic.CachedNode8Shards.S023
import BFAsymptotic.CachedNode8Shards.S024
import BFAsymptotic.CachedNode8Shards.S025
import BFAsymptotic.CachedNode8Shards.S026
import BFAsymptotic.CachedNode8Shards.S027
import BFAsymptotic.CachedNode8Shards.S028
import BFAsymptotic.CachedNode8Shards.S029
import BFAsymptotic.CachedNode8Shards.S030
import BFAsymptotic.CachedNode8Shards.S031
import BFAsymptotic.CachedNode8Shards.S032
import BFAsymptotic.CachedNode8Shards.S033
import BFAsymptotic.CachedNode8Shards.S034
import BFAsymptotic.CachedNode8Shards.S035
import BFAsymptotic.CachedNode8Shards.S036
import BFAsymptotic.CachedNode8Shards.S037
import BFAsymptotic.CachedNode8Shards.S038
import BFAsymptotic.CachedNode8Shards.S039
import BFAsymptotic.CachedNode8Shards.S040
import BFAsymptotic.CachedNode8Shards.S041
import BFAsymptotic.CachedNode8Shards.S042
import BFAsymptotic.CachedNode8Shards.S043
import BFAsymptotic.CachedNode8Shards.S044
import BFAsymptotic.CachedNode8Shards.S045
import BFAsymptotic.CachedNode8Shards.S046
import BFAsymptotic.CachedNode8Shards.S047
import BFAsymptotic.CachedNode8Shards.S048
import BFAsymptotic.CachedNode8Shards.S049
import BFAsymptotic.CachedNode8Shards.S050
import BFAsymptotic.CachedNode8Shards.S051
import BFAsymptotic.CachedNode8Shards.S052
import BFAsymptotic.CachedNode8Shards.S053
import BFAsymptotic.CachedNode8Shards.S054
import BFAsymptotic.CachedNode8Shards.S055
import BFAsymptotic.CachedNode8Shards.S056
import BFAsymptotic.CachedNode8Shards.S057
import BFAsymptotic.CachedNode8Shards.S058
import BFAsymptotic.CachedNode8Shards.S059
import BFAsymptotic.CachedNode8Shards.S060
import BFAsymptotic.CachedNode8Shards.S061
import BFAsymptotic.CachedNode8Shards.S062
import BFAsymptotic.CachedNode8Shards.S063
import BFAsymptotic.CachedNode8Shards.S064
import BFAsymptotic.CachedNode8Shards.S065
import BFAsymptotic.CachedNode8Shards.S066
import BFAsymptotic.CachedNode8Shards.S067
import BFAsymptotic.CachedNode8Shards.S068
import BFAsymptotic.CachedNode8Shards.S069
import BFAsymptotic.CachedNode8Shards.S070
import BFAsymptotic.CachedNode8Shards.S071
import BFAsymptotic.CachedNode8Shards.S072
import BFAsymptotic.CachedNode8Shards.S073
import BFAsymptotic.ArchivedArithmetic

namespace BFAsymptotic.ExactNode.CachedNode8
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000


private theorem checkedRange_0_2 (b : ℕ) (hl : 0 ≤ b) (hh : b < 16) : b < 590 → block b = true := by
  by_cases hm : b < 8
  · exact checked_S000 b hl (by omega)
  · exact checked_S001 b (by omega) hh

private theorem checkedRange_2_4 (b : ℕ) (hl : 16 ≤ b) (hh : b < 32) : b < 590 → block b = true := by
  by_cases hm : b < 24
  · exact checked_S002 b hl (by omega)
  · exact checked_S003 b (by omega) hh

private theorem checkedRange_0_4 (b : ℕ) (hl : 0 ≤ b) (hh : b < 32) : b < 590 → block b = true := by
  by_cases hm : b < 16
  · exact checkedRange_0_2 b hl (by omega)
  · exact checkedRange_2_4 b (by omega) hh

private theorem checkedRange_4_6 (b : ℕ) (hl : 32 ≤ b) (hh : b < 48) : b < 590 → block b = true := by
  by_cases hm : b < 40
  · exact checked_S004 b hl (by omega)
  · exact checked_S005 b (by omega) hh

private theorem checkedRange_7_9 (b : ℕ) (hl : 56 ≤ b) (hh : b < 72) : b < 590 → block b = true := by
  by_cases hm : b < 64
  · exact checked_S007 b hl (by omega)
  · exact checked_S008 b (by omega) hh

private theorem checkedRange_6_9 (b : ℕ) (hl : 48 ≤ b) (hh : b < 72) : b < 590 → block b = true := by
  by_cases hm : b < 56
  · exact checked_S006 b hl (by omega)
  · exact checkedRange_7_9 b (by omega) hh

private theorem checkedRange_4_9 (b : ℕ) (hl : 32 ≤ b) (hh : b < 72) : b < 590 → block b = true := by
  by_cases hm : b < 48
  · exact checkedRange_4_6 b hl (by omega)
  · exact checkedRange_6_9 b (by omega) hh

private theorem checkedRange_0_9 (b : ℕ) (hl : 0 ≤ b) (hh : b < 72) : b < 590 → block b = true := by
  by_cases hm : b < 32
  · exact checkedRange_0_4 b hl (by omega)
  · exact checkedRange_4_9 b (by omega) hh

private theorem checkedRange_9_11 (b : ℕ) (hl : 72 ≤ b) (hh : b < 88) : b < 590 → block b = true := by
  by_cases hm : b < 80
  · exact checked_S009 b hl (by omega)
  · exact checked_S010 b (by omega) hh

private theorem checkedRange_11_13 (b : ℕ) (hl : 88 ≤ b) (hh : b < 104) : b < 590 → block b = true := by
  by_cases hm : b < 96
  · exact checked_S011 b hl (by omega)
  · exact checked_S012 b (by omega) hh

private theorem checkedRange_9_13 (b : ℕ) (hl : 72 ≤ b) (hh : b < 104) : b < 590 → block b = true := by
  by_cases hm : b < 88
  · exact checkedRange_9_11 b hl (by omega)
  · exact checkedRange_11_13 b (by omega) hh

private theorem checkedRange_13_15 (b : ℕ) (hl : 104 ≤ b) (hh : b < 120) : b < 590 → block b = true := by
  by_cases hm : b < 112
  · exact checked_S013 b hl (by omega)
  · exact checked_S014 b (by omega) hh

private theorem checkedRange_16_18 (b : ℕ) (hl : 128 ≤ b) (hh : b < 144) : b < 590 → block b = true := by
  by_cases hm : b < 136
  · exact checked_S016 b hl (by omega)
  · exact checked_S017 b (by omega) hh

private theorem checkedRange_15_18 (b : ℕ) (hl : 120 ≤ b) (hh : b < 144) : b < 590 → block b = true := by
  by_cases hm : b < 128
  · exact checked_S015 b hl (by omega)
  · exact checkedRange_16_18 b (by omega) hh

private theorem checkedRange_13_18 (b : ℕ) (hl : 104 ≤ b) (hh : b < 144) : b < 590 → block b = true := by
  by_cases hm : b < 120
  · exact checkedRange_13_15 b hl (by omega)
  · exact checkedRange_15_18 b (by omega) hh

private theorem checkedRange_9_18 (b : ℕ) (hl : 72 ≤ b) (hh : b < 144) : b < 590 → block b = true := by
  by_cases hm : b < 104
  · exact checkedRange_9_13 b hl (by omega)
  · exact checkedRange_13_18 b (by omega) hh

private theorem checkedRange_0_18 (b : ℕ) (hl : 0 ≤ b) (hh : b < 144) : b < 590 → block b = true := by
  by_cases hm : b < 72
  · exact checkedRange_0_9 b hl (by omega)
  · exact checkedRange_9_18 b (by omega) hh

private theorem checkedRange_18_20 (b : ℕ) (hl : 144 ≤ b) (hh : b < 160) : b < 590 → block b = true := by
  by_cases hm : b < 152
  · exact checked_S018 b hl (by omega)
  · exact checked_S019 b (by omega) hh

private theorem checkedRange_20_22 (b : ℕ) (hl : 160 ≤ b) (hh : b < 176) : b < 590 → block b = true := by
  by_cases hm : b < 168
  · exact checked_S020 b hl (by omega)
  · exact checked_S021 b (by omega) hh

private theorem checkedRange_18_22 (b : ℕ) (hl : 144 ≤ b) (hh : b < 176) : b < 590 → block b = true := by
  by_cases hm : b < 160
  · exact checkedRange_18_20 b hl (by omega)
  · exact checkedRange_20_22 b (by omega) hh

private theorem checkedRange_22_24 (b : ℕ) (hl : 176 ≤ b) (hh : b < 192) : b < 590 → block b = true := by
  by_cases hm : b < 184
  · exact checked_S022 b hl (by omega)
  · exact checked_S023 b (by omega) hh

private theorem checkedRange_25_27 (b : ℕ) (hl : 200 ≤ b) (hh : b < 216) : b < 590 → block b = true := by
  by_cases hm : b < 208
  · exact checked_S025 b hl (by omega)
  · exact checked_S026 b (by omega) hh

private theorem checkedRange_24_27 (b : ℕ) (hl : 192 ≤ b) (hh : b < 216) : b < 590 → block b = true := by
  by_cases hm : b < 200
  · exact checked_S024 b hl (by omega)
  · exact checkedRange_25_27 b (by omega) hh

private theorem checkedRange_22_27 (b : ℕ) (hl : 176 ≤ b) (hh : b < 216) : b < 590 → block b = true := by
  by_cases hm : b < 192
  · exact checkedRange_22_24 b hl (by omega)
  · exact checkedRange_24_27 b (by omega) hh

private theorem checkedRange_18_27 (b : ℕ) (hl : 144 ≤ b) (hh : b < 216) : b < 590 → block b = true := by
  by_cases hm : b < 176
  · exact checkedRange_18_22 b hl (by omega)
  · exact checkedRange_22_27 b (by omega) hh

private theorem checkedRange_27_29 (b : ℕ) (hl : 216 ≤ b) (hh : b < 232) : b < 590 → block b = true := by
  by_cases hm : b < 224
  · exact checked_S027 b hl (by omega)
  · exact checked_S028 b (by omega) hh

private theorem checkedRange_30_32 (b : ℕ) (hl : 240 ≤ b) (hh : b < 256) : b < 590 → block b = true := by
  by_cases hm : b < 248
  · exact checked_S030 b hl (by omega)
  · exact checked_S031 b (by omega) hh

private theorem checkedRange_29_32 (b : ℕ) (hl : 232 ≤ b) (hh : b < 256) : b < 590 → block b = true := by
  by_cases hm : b < 240
  · exact checked_S029 b hl (by omega)
  · exact checkedRange_30_32 b (by omega) hh

private theorem checkedRange_27_32 (b : ℕ) (hl : 216 ≤ b) (hh : b < 256) : b < 590 → block b = true := by
  by_cases hm : b < 232
  · exact checkedRange_27_29 b hl (by omega)
  · exact checkedRange_29_32 b (by omega) hh

private theorem checkedRange_32_34 (b : ℕ) (hl : 256 ≤ b) (hh : b < 272) : b < 590 → block b = true := by
  by_cases hm : b < 264
  · exact checked_S032 b hl (by omega)
  · exact checked_S033 b (by omega) hh

private theorem checkedRange_35_37 (b : ℕ) (hl : 280 ≤ b) (hh : b < 296) : b < 590 → block b = true := by
  by_cases hm : b < 288
  · exact checked_S035 b hl (by omega)
  · exact checked_S036 b (by omega) hh

private theorem checkedRange_34_37 (b : ℕ) (hl : 272 ≤ b) (hh : b < 296) : b < 590 → block b = true := by
  by_cases hm : b < 280
  · exact checked_S034 b hl (by omega)
  · exact checkedRange_35_37 b (by omega) hh

private theorem checkedRange_32_37 (b : ℕ) (hl : 256 ≤ b) (hh : b < 296) : b < 590 → block b = true := by
  by_cases hm : b < 272
  · exact checkedRange_32_34 b hl (by omega)
  · exact checkedRange_34_37 b (by omega) hh

private theorem checkedRange_27_37 (b : ℕ) (hl : 216 ≤ b) (hh : b < 296) : b < 590 → block b = true := by
  by_cases hm : b < 256
  · exact checkedRange_27_32 b hl (by omega)
  · exact checkedRange_32_37 b (by omega) hh

private theorem checkedRange_18_37 (b : ℕ) (hl : 144 ≤ b) (hh : b < 296) : b < 590 → block b = true := by
  by_cases hm : b < 216
  · exact checkedRange_18_27 b hl (by omega)
  · exact checkedRange_27_37 b (by omega) hh

private theorem checkedRange_0_37 (b : ℕ) (hl : 0 ≤ b) (hh : b < 296) : b < 590 → block b = true := by
  by_cases hm : b < 144
  · exact checkedRange_0_18 b hl (by omega)
  · exact checkedRange_18_37 b (by omega) hh

private theorem checkedRange_37_39 (b : ℕ) (hl : 296 ≤ b) (hh : b < 312) : b < 590 → block b = true := by
  by_cases hm : b < 304
  · exact checked_S037 b hl (by omega)
  · exact checked_S038 b (by omega) hh

private theorem checkedRange_39_41 (b : ℕ) (hl : 312 ≤ b) (hh : b < 328) : b < 590 → block b = true := by
  by_cases hm : b < 320
  · exact checked_S039 b hl (by omega)
  · exact checked_S040 b (by omega) hh

private theorem checkedRange_37_41 (b : ℕ) (hl : 296 ≤ b) (hh : b < 328) : b < 590 → block b = true := by
  by_cases hm : b < 312
  · exact checkedRange_37_39 b hl (by omega)
  · exact checkedRange_39_41 b (by omega) hh

private theorem checkedRange_41_43 (b : ℕ) (hl : 328 ≤ b) (hh : b < 344) : b < 590 → block b = true := by
  by_cases hm : b < 336
  · exact checked_S041 b hl (by omega)
  · exact checked_S042 b (by omega) hh

private theorem checkedRange_44_46 (b : ℕ) (hl : 352 ≤ b) (hh : b < 368) : b < 590 → block b = true := by
  by_cases hm : b < 360
  · exact checked_S044 b hl (by omega)
  · exact checked_S045 b (by omega) hh

private theorem checkedRange_43_46 (b : ℕ) (hl : 344 ≤ b) (hh : b < 368) : b < 590 → block b = true := by
  by_cases hm : b < 352
  · exact checked_S043 b hl (by omega)
  · exact checkedRange_44_46 b (by omega) hh

private theorem checkedRange_41_46 (b : ℕ) (hl : 328 ≤ b) (hh : b < 368) : b < 590 → block b = true := by
  by_cases hm : b < 344
  · exact checkedRange_41_43 b hl (by omega)
  · exact checkedRange_43_46 b (by omega) hh

private theorem checkedRange_37_46 (b : ℕ) (hl : 296 ≤ b) (hh : b < 368) : b < 590 → block b = true := by
  by_cases hm : b < 328
  · exact checkedRange_37_41 b hl (by omega)
  · exact checkedRange_41_46 b (by omega) hh

private theorem checkedRange_46_48 (b : ℕ) (hl : 368 ≤ b) (hh : b < 384) : b < 590 → block b = true := by
  by_cases hm : b < 376
  · exact checked_S046 b hl (by omega)
  · exact checked_S047 b (by omega) hh

private theorem checkedRange_48_50 (b : ℕ) (hl : 384 ≤ b) (hh : b < 400) : b < 590 → block b = true := by
  by_cases hm : b < 392
  · exact checked_S048 b hl (by omega)
  · exact checked_S049 b (by omega) hh

private theorem checkedRange_46_50 (b : ℕ) (hl : 368 ≤ b) (hh : b < 400) : b < 590 → block b = true := by
  by_cases hm : b < 384
  · exact checkedRange_46_48 b hl (by omega)
  · exact checkedRange_48_50 b (by omega) hh

private theorem checkedRange_50_52 (b : ℕ) (hl : 400 ≤ b) (hh : b < 416) : b < 590 → block b = true := by
  by_cases hm : b < 408
  · exact checked_S050 b hl (by omega)
  · exact checked_S051 b (by omega) hh

private theorem checkedRange_53_55 (b : ℕ) (hl : 424 ≤ b) (hh : b < 440) : b < 590 → block b = true := by
  by_cases hm : b < 432
  · exact checked_S053 b hl (by omega)
  · exact checked_S054 b (by omega) hh

private theorem checkedRange_52_55 (b : ℕ) (hl : 416 ≤ b) (hh : b < 440) : b < 590 → block b = true := by
  by_cases hm : b < 424
  · exact checked_S052 b hl (by omega)
  · exact checkedRange_53_55 b (by omega) hh

private theorem checkedRange_50_55 (b : ℕ) (hl : 400 ≤ b) (hh : b < 440) : b < 590 → block b = true := by
  by_cases hm : b < 416
  · exact checkedRange_50_52 b hl (by omega)
  · exact checkedRange_52_55 b (by omega) hh

private theorem checkedRange_46_55 (b : ℕ) (hl : 368 ≤ b) (hh : b < 440) : b < 590 → block b = true := by
  by_cases hm : b < 400
  · exact checkedRange_46_50 b hl (by omega)
  · exact checkedRange_50_55 b (by omega) hh

private theorem checkedRange_37_55 (b : ℕ) (hl : 296 ≤ b) (hh : b < 440) : b < 590 → block b = true := by
  by_cases hm : b < 368
  · exact checkedRange_37_46 b hl (by omega)
  · exact checkedRange_46_55 b (by omega) hh

private theorem checkedRange_55_57 (b : ℕ) (hl : 440 ≤ b) (hh : b < 456) : b < 590 → block b = true := by
  by_cases hm : b < 448
  · exact checked_S055 b hl (by omega)
  · exact checked_S056 b (by omega) hh

private theorem checkedRange_57_59 (b : ℕ) (hl : 456 ≤ b) (hh : b < 472) : b < 590 → block b = true := by
  by_cases hm : b < 464
  · exact checked_S057 b hl (by omega)
  · exact checked_S058 b (by omega) hh

private theorem checkedRange_55_59 (b : ℕ) (hl : 440 ≤ b) (hh : b < 472) : b < 590 → block b = true := by
  by_cases hm : b < 456
  · exact checkedRange_55_57 b hl (by omega)
  · exact checkedRange_57_59 b (by omega) hh

private theorem checkedRange_59_61 (b : ℕ) (hl : 472 ≤ b) (hh : b < 488) : b < 590 → block b = true := by
  by_cases hm : b < 480
  · exact checked_S059 b hl (by omega)
  · exact checked_S060 b (by omega) hh

private theorem checkedRange_62_64 (b : ℕ) (hl : 496 ≤ b) (hh : b < 512) : b < 590 → block b = true := by
  by_cases hm : b < 504
  · exact checked_S062 b hl (by omega)
  · exact checked_S063 b (by omega) hh

private theorem checkedRange_61_64 (b : ℕ) (hl : 488 ≤ b) (hh : b < 512) : b < 590 → block b = true := by
  by_cases hm : b < 496
  · exact checked_S061 b hl (by omega)
  · exact checkedRange_62_64 b (by omega) hh

private theorem checkedRange_59_64 (b : ℕ) (hl : 472 ≤ b) (hh : b < 512) : b < 590 → block b = true := by
  by_cases hm : b < 488
  · exact checkedRange_59_61 b hl (by omega)
  · exact checkedRange_61_64 b (by omega) hh

private theorem checkedRange_55_64 (b : ℕ) (hl : 440 ≤ b) (hh : b < 512) : b < 590 → block b = true := by
  by_cases hm : b < 472
  · exact checkedRange_55_59 b hl (by omega)
  · exact checkedRange_59_64 b (by omega) hh

private theorem checkedRange_64_66 (b : ℕ) (hl : 512 ≤ b) (hh : b < 528) : b < 590 → block b = true := by
  by_cases hm : b < 520
  · exact checked_S064 b hl (by omega)
  · exact checked_S065 b (by omega) hh

private theorem checkedRange_67_69 (b : ℕ) (hl : 536 ≤ b) (hh : b < 552) : b < 590 → block b = true := by
  by_cases hm : b < 544
  · exact checked_S067 b hl (by omega)
  · exact checked_S068 b (by omega) hh

private theorem checkedRange_66_69 (b : ℕ) (hl : 528 ≤ b) (hh : b < 552) : b < 590 → block b = true := by
  by_cases hm : b < 536
  · exact checked_S066 b hl (by omega)
  · exact checkedRange_67_69 b (by omega) hh

private theorem checkedRange_64_69 (b : ℕ) (hl : 512 ≤ b) (hh : b < 552) : b < 590 → block b = true := by
  by_cases hm : b < 528
  · exact checkedRange_64_66 b hl (by omega)
  · exact checkedRange_66_69 b (by omega) hh

private theorem checkedRange_69_71 (b : ℕ) (hl : 552 ≤ b) (hh : b < 568) : b < 590 → block b = true := by
  by_cases hm : b < 560
  · exact checked_S069 b hl (by omega)
  · exact checked_S070 b (by omega) hh

private theorem checkedRange_72_74 (b : ℕ) (hl : 576 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 584
  · exact checked_S072 b hl (by omega)
  · exact checked_S073 b (by omega) hh

private theorem checkedRange_71_74 (b : ℕ) (hl : 568 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 576
  · exact checked_S071 b hl (by omega)
  · exact checkedRange_72_74 b (by omega) hh

private theorem checkedRange_69_74 (b : ℕ) (hl : 552 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 568
  · exact checkedRange_69_71 b hl (by omega)
  · exact checkedRange_71_74 b (by omega) hh

private theorem checkedRange_64_74 (b : ℕ) (hl : 512 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 552
  · exact checkedRange_64_69 b hl (by omega)
  · exact checkedRange_69_74 b (by omega) hh

private theorem checkedRange_55_74 (b : ℕ) (hl : 440 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 512
  · exact checkedRange_55_64 b hl (by omega)
  · exact checkedRange_64_74 b (by omega) hh

private theorem checkedRange_37_74 (b : ℕ) (hl : 296 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 440
  · exact checkedRange_37_55 b hl (by omega)
  · exact checkedRange_55_74 b (by omega) hh

private theorem checkedRange_0_74 (b : ℕ) (hl : 0 ≤ b) (hh : b < 592) : b < 590 → block b = true := by
  by_cases hm : b < 296
  · exact checkedRange_0_37 b hl (by omega)
  · exact checkedRange_37_74 b (by omega) hh

private theorem checked (i : Fin numRows) : rootOK i = true := by
  have hi : i.val/14 < 590 := by have := i.isLt; change i.val < 8249 at this; omega
  have h := checkedRange_0_74 (i.val/14) (Nat.zero_le _) (by omega) hi
  exact local_block_sound rootOK ((i.val/14)*14) 14 h i (by omega)

private theorem edgeMass : (∑ a, codeMass 8 a) = 1 := by rw [← List.sum_ofFn]; decide +kernel
private theorem weights : (∑ a, codeWeights 8 a) = 23*8 := by rw [← List.sum_ofFn]; decide +kernel
private theorem prob : (List.finRange 20).all (fun a => decide (codeMass 8 a = (codeWeights 8 a : ℚ)/(23*8 : ℕ))) = true := by decide +kernel

def archiveValue : ℚ :=
  let (L,A,C) := ArchivedArithmetic.rawNode 7
  A-rate*L+C

private theorem endpoint : (((row 0).code % nodeRadix^23/nodeRadix^22 : ℕ) : ℚ) - ((23*8 : ℕ) : ℚ)^22*(nodeShift+nodeDebit*22) =
    (nodeS*((23*8 : ℕ) : ℚ)^22) * archiveValue := by decide +kernel

theorem node_exact (p : LayerScale) : nodeAverage 22 3 8 p (fastSettlement Archive.lowLookup) rate = archiveValue := by
  rw [packed_node_valid (numRows-1) 8 row p (by decide) weights edgeMass
    (fun a => of_decide_eq_true (List.all_eq_true.mp prob a (by simp)))
    (by decide +kernel) (by decide +kernel)
    (fun j => row_cached_sound archivedBoundaryCache archived_boundary_cache_valid hint (numRows-1) 8 row 22 j (checked j)), endpoint]
  norm_num [mul_div_cancel_left₀]

end BFAsymptotic.ExactNode.CachedNode8
