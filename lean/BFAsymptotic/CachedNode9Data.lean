import BFAsymptotic.CachedNode9Data.C000
import BFAsymptotic.CachedNode9Data.C001
import BFAsymptotic.CachedNode9Data.C002
import BFAsymptotic.CachedNode9Data.C003
import BFAsymptotic.CachedNode9Data.C004
import BFAsymptotic.CachedNode9Data.C005
import BFAsymptotic.CachedNode9Data.C006
import BFAsymptotic.CachedNode9Data.C007
import BFAsymptotic.CachedNode9Data.C008
import BFAsymptotic.CachedNode9Data.C009
import BFAsymptotic.CachedNode9Data.C010
import BFAsymptotic.CachedNode9Data.C011
import BFAsymptotic.CachedNode9Data.C012
import BFAsymptotic.CachedNode9Data.C013
import BFAsymptotic.CachedNode9Data.C014
import BFAsymptotic.CachedNode9Data.C015
import BFAsymptotic.CachedNode9Data.C016
import BFAsymptotic.CachedNode9Data.C017
import BFAsymptotic.CachedNode9Data.C018
import BFAsymptotic.CachedNode9Data.C019
import BFAsymptotic.CachedNode9Data.C020
import BFAsymptotic.CachedNode9Data.C021
import BFAsymptotic.CachedNode9Data.C022
import BFAsymptotic.CachedNode9Data.C023
import BFAsymptotic.CachedNode9Data.C024
import BFAsymptotic.CachedNode9Data.C025
import BFAsymptotic.CachedNode9Data.C026
import BFAsymptotic.CachedNode9Data.C027
import BFAsymptotic.CachedNode9Data.C028
import BFAsymptotic.CachedNode9Data.C029
import BFAsymptotic.CachedNode9Data.C030
import BFAsymptotic.CachedNode9Data.C031
import BFAsymptotic.CachedNode9Data.C032
import BFAsymptotic.CachedNode9Data.C033
import BFAsymptotic.CachedNode9Data.C034
import BFAsymptotic.CachedNode9Data.C035
import BFAsymptotic.CachedNode9Data.C036
import BFAsymptotic.CachedNode9Data.C037
import BFAsymptotic.CachedNode9Data.C038
import BFAsymptotic.CachedNode9Data.C039
import BFAsymptotic.CachedNode9Data.C040
import BFAsymptotic.CachedNode9Data.C041
import BFAsymptotic.CachedNode9Data.C042
import BFAsymptotic.CachedNode9Data.C043
import BFAsymptotic.CachedNode9Data.C044
import BFAsymptotic.CachedNode9Data.C045
import BFAsymptotic.CachedNode9Data.C046
import BFAsymptotic.CachedNode9Data.C047
import BFAsymptotic.CachedNode9Data.C048
import BFAsymptotic.CachedNode9Data.C049
import BFAsymptotic.CachedNode9Data.C050
import BFAsymptotic.CachedNode9Data.C051

namespace BFAsymptotic.ExactNode.CachedNode9
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private def select_C000 (i : ℕ) : Array (PackedRow × ℕ) := page_C000 (i%16)
private def select_C001 (i : ℕ) : Array (PackedRow × ℕ) := page_C001 (i%16)
private def select_C002 (i : ℕ) : Array (PackedRow × ℕ) := page_C002 (i%16)
private def select_C003 (i : ℕ) : Array (PackedRow × ℕ) := page_C003 (i%16)
private def select_C004 (i : ℕ) : Array (PackedRow × ℕ) := page_C004 (i%16)
private def select_C005 (i : ℕ) : Array (PackedRow × ℕ) := page_C005 (i%16)
private def select_C006 (i : ℕ) : Array (PackedRow × ℕ) := page_C006 (i%16)
private def select_C007 (i : ℕ) : Array (PackedRow × ℕ) := page_C007 (i%16)
private def select_C008 (i : ℕ) : Array (PackedRow × ℕ) := page_C008 (i%16)
private def select_C009 (i : ℕ) : Array (PackedRow × ℕ) := page_C009 (i%16)
private def select_C010 (i : ℕ) : Array (PackedRow × ℕ) := page_C010 (i%16)
private def select_C011 (i : ℕ) : Array (PackedRow × ℕ) := page_C011 (i%16)
private def select_C012 (i : ℕ) : Array (PackedRow × ℕ) := page_C012 (i%16)
private def select_C013 (i : ℕ) : Array (PackedRow × ℕ) := page_C013 (i%16)
private def select_C014 (i : ℕ) : Array (PackedRow × ℕ) := page_C014 (i%16)
private def select_C015 (i : ℕ) : Array (PackedRow × ℕ) := page_C015 (i%16)
private def select_C016 (i : ℕ) : Array (PackedRow × ℕ) := page_C016 (i%16)
private def select_C017 (i : ℕ) : Array (PackedRow × ℕ) := page_C017 (i%16)
private def select_C018 (i : ℕ) : Array (PackedRow × ℕ) := page_C018 (i%16)
private def select_C019 (i : ℕ) : Array (PackedRow × ℕ) := page_C019 (i%16)
private def select_C020 (i : ℕ) : Array (PackedRow × ℕ) := page_C020 (i%16)
private def select_C021 (i : ℕ) : Array (PackedRow × ℕ) := page_C021 (i%16)
private def select_C022 (i : ℕ) : Array (PackedRow × ℕ) := page_C022 (i%16)
private def select_C023 (i : ℕ) : Array (PackedRow × ℕ) := page_C023 (i%16)
private def select_C024 (i : ℕ) : Array (PackedRow × ℕ) := page_C024 (i%16)
private def select_C025 (i : ℕ) : Array (PackedRow × ℕ) := page_C025 (i%16)
private def select_C026 (i : ℕ) : Array (PackedRow × ℕ) := page_C026 (i%16)
private def select_C027 (i : ℕ) : Array (PackedRow × ℕ) := page_C027 (i%16)
private def select_C028 (i : ℕ) : Array (PackedRow × ℕ) := page_C028 (i%16)
private def select_C029 (i : ℕ) : Array (PackedRow × ℕ) := page_C029 (i%16)
private def select_C030 (i : ℕ) : Array (PackedRow × ℕ) := page_C030 (i%16)
private def select_C031 (i : ℕ) : Array (PackedRow × ℕ) := page_C031 (i%16)
private def select_C032 (i : ℕ) : Array (PackedRow × ℕ) := page_C032 (i%16)
private def select_C033 (i : ℕ) : Array (PackedRow × ℕ) := page_C033 (i%16)
private def select_C034 (i : ℕ) : Array (PackedRow × ℕ) := page_C034 (i%16)
private def select_C035 (i : ℕ) : Array (PackedRow × ℕ) := page_C035 (i%16)
private def select_C036 (i : ℕ) : Array (PackedRow × ℕ) := page_C036 (i%16)
private def select_C037 (i : ℕ) : Array (PackedRow × ℕ) := page_C037 (i%16)
private def select_C038 (i : ℕ) : Array (PackedRow × ℕ) := page_C038 (i%16)
private def select_C039 (i : ℕ) : Array (PackedRow × ℕ) := page_C039 (i%16)
private def select_C040 (i : ℕ) : Array (PackedRow × ℕ) := page_C040 (i%16)
private def select_C041 (i : ℕ) : Array (PackedRow × ℕ) := page_C041 (i%16)
private def select_C042 (i : ℕ) : Array (PackedRow × ℕ) := page_C042 (i%16)
private def select_C043 (i : ℕ) : Array (PackedRow × ℕ) := page_C043 (i%16)
private def select_C044 (i : ℕ) : Array (PackedRow × ℕ) := page_C044 (i%16)
private def select_C045 (i : ℕ) : Array (PackedRow × ℕ) := page_C045 (i%16)
private def select_C046 (i : ℕ) : Array (PackedRow × ℕ) := page_C046 (i%16)
private def select_C047 (i : ℕ) : Array (PackedRow × ℕ) := page_C047 (i%16)
private def select_C048 (i : ℕ) : Array (PackedRow × ℕ) := page_C048 (i%16)
private def select_C049 (i : ℕ) : Array (PackedRow × ℕ) := page_C049 (i%16)
private def select_C050 (i : ℕ) : Array (PackedRow × ℕ) := page_C050 (i%16)
private def select_C051 (i : ℕ) : Array (PackedRow × ℕ) := page_C051 (i%16)
private def branches_1_3 (i : ℕ) : Array (PackedRow × ℕ) := if i < 32 then select_C001 i else select_C002 i
private def branches_0_3 (i : ℕ) : Array (PackedRow × ℕ) := if i < 16 then select_C000 i else branches_1_3 i
private def branches_4_6 (i : ℕ) : Array (PackedRow × ℕ) := if i < 80 then select_C004 i else select_C005 i
private def branches_3_6 (i : ℕ) : Array (PackedRow × ℕ) := if i < 64 then select_C003 i else branches_4_6 i
private def branches_0_6 (i : ℕ) : Array (PackedRow × ℕ) := if i < 48 then branches_0_3 i else branches_3_6 i
private def branches_7_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 128 then select_C007 i else select_C008 i
private def branches_6_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 112 then select_C006 i else branches_7_9 i
private def branches_9_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 160 then select_C009 i else select_C010 i
private def branches_11_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 192 then select_C011 i else select_C012 i
private def branches_9_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 176 then branches_9_11 i else branches_11_13 i
private def branches_6_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 144 then branches_6_9 i else branches_9_13 i
private def branches_0_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 96 then branches_0_6 i else branches_6_13 i
private def branches_14_16 (i : ℕ) : Array (PackedRow × ℕ) := if i < 240 then select_C014 i else select_C015 i
private def branches_13_16 (i : ℕ) : Array (PackedRow × ℕ) := if i < 224 then select_C013 i else branches_14_16 i
private def branches_17_19 (i : ℕ) : Array (PackedRow × ℕ) := if i < 288 then select_C017 i else select_C018 i
private def branches_16_19 (i : ℕ) : Array (PackedRow × ℕ) := if i < 272 then select_C016 i else branches_17_19 i
private def branches_13_19 (i : ℕ) : Array (PackedRow × ℕ) := if i < 256 then branches_13_16 i else branches_16_19 i
private def branches_20_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 336 then select_C020 i else select_C021 i
private def branches_19_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 320 then select_C019 i else branches_20_22 i
private def branches_22_24 (i : ℕ) : Array (PackedRow × ℕ) := if i < 368 then select_C022 i else select_C023 i
private def branches_24_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 400 then select_C024 i else select_C025 i
private def branches_22_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 384 then branches_22_24 i else branches_24_26 i
private def branches_19_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 352 then branches_19_22 i else branches_22_26 i
private def branches_13_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 304 then branches_13_19 i else branches_19_26 i
private def branches_0_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 208 then branches_0_13 i else branches_13_26 i
private def branches_27_29 (i : ℕ) : Array (PackedRow × ℕ) := if i < 448 then select_C027 i else select_C028 i
private def branches_26_29 (i : ℕ) : Array (PackedRow × ℕ) := if i < 432 then select_C026 i else branches_27_29 i
private def branches_30_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 496 then select_C030 i else select_C031 i
private def branches_29_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 480 then select_C029 i else branches_30_32 i
private def branches_26_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 464 then branches_26_29 i else branches_29_32 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 544 then select_C033 i else select_C034 i
private def branches_32_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 528 then select_C032 i else branches_33_35 i
private def branches_35_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 576 then select_C035 i else select_C036 i
private def branches_37_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 608 then select_C037 i else select_C038 i
private def branches_35_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 592 then branches_35_37 i else branches_37_39 i
private def branches_32_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 560 then branches_32_35 i else branches_35_39 i
private def branches_26_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 512 then branches_26_32 i else branches_32_39 i
private def branches_40_42 (i : ℕ) : Array (PackedRow × ℕ) := if i < 656 then select_C040 i else select_C041 i
private def branches_39_42 (i : ℕ) : Array (PackedRow × ℕ) := if i < 640 then select_C039 i else branches_40_42 i
private def branches_43_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 704 then select_C043 i else select_C044 i
private def branches_42_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 688 then select_C042 i else branches_43_45 i
private def branches_39_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 672 then branches_39_42 i else branches_42_45 i
private def branches_46_48 (i : ℕ) : Array (PackedRow × ℕ) := if i < 752 then select_C046 i else select_C047 i
private def branches_45_48 (i : ℕ) : Array (PackedRow × ℕ) := if i < 736 then select_C045 i else branches_46_48 i
private def branches_48_50 (i : ℕ) : Array (PackedRow × ℕ) := if i < 784 then select_C048 i else select_C049 i
private def branches_50_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 816 then select_C050 i else select_C051 i
private def branches_48_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 800 then branches_48_50 i else branches_50_52 i
private def branches_45_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 768 then branches_45_48 i else branches_48_52 i
private def branches_39_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 720 then branches_39_45 i else branches_45_52 i
private def branches_26_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 624 then branches_26_39 i else branches_39_52 i
private def branches_0_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 416 then branches_0_26 i else branches_26_52 i

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_52 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 11560

end BFAsymptotic.ExactNode.CachedNode9
