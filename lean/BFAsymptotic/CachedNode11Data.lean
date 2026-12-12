import BFAsymptotic.CachedNode11Data.C000
import BFAsymptotic.CachedNode11Data.C001
import BFAsymptotic.CachedNode11Data.C002
import BFAsymptotic.CachedNode11Data.C003
import BFAsymptotic.CachedNode11Data.C004
import BFAsymptotic.CachedNode11Data.C005
import BFAsymptotic.CachedNode11Data.C006
import BFAsymptotic.CachedNode11Data.C007
import BFAsymptotic.CachedNode11Data.C008
import BFAsymptotic.CachedNode11Data.C009
import BFAsymptotic.CachedNode11Data.C010
import BFAsymptotic.CachedNode11Data.C011
import BFAsymptotic.CachedNode11Data.C012
import BFAsymptotic.CachedNode11Data.C013
import BFAsymptotic.CachedNode11Data.C014
import BFAsymptotic.CachedNode11Data.C015
import BFAsymptotic.CachedNode11Data.C016
import BFAsymptotic.CachedNode11Data.C017
import BFAsymptotic.CachedNode11Data.C018
import BFAsymptotic.CachedNode11Data.C019
import BFAsymptotic.CachedNode11Data.C020
import BFAsymptotic.CachedNode11Data.C021
import BFAsymptotic.CachedNode11Data.C022
import BFAsymptotic.CachedNode11Data.C023
import BFAsymptotic.CachedNode11Data.C024
import BFAsymptotic.CachedNode11Data.C025
import BFAsymptotic.CachedNode11Data.C026
import BFAsymptotic.CachedNode11Data.C027
import BFAsymptotic.CachedNode11Data.C028
import BFAsymptotic.CachedNode11Data.C029
import BFAsymptotic.CachedNode11Data.C030
import BFAsymptotic.CachedNode11Data.C031
import BFAsymptotic.CachedNode11Data.C032
import BFAsymptotic.CachedNode11Data.C033
import BFAsymptotic.CachedNode11Data.C034
import BFAsymptotic.CachedNode11Data.C035
import BFAsymptotic.CachedNode11Data.C036
import BFAsymptotic.CachedNode11Data.C037
import BFAsymptotic.CachedNode11Data.C038
import BFAsymptotic.CachedNode11Data.C039
import BFAsymptotic.CachedNode11Data.C040
import BFAsymptotic.CachedNode11Data.C041
import BFAsymptotic.CachedNode11Data.C042
import BFAsymptotic.CachedNode11Data.C043
import BFAsymptotic.CachedNode11Data.C044
import BFAsymptotic.CachedNode11Data.C045
import BFAsymptotic.CachedNode11Data.C046

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private def select_C000 (i : ℕ) : Array (PackedRow × ℕ) := page_C000 (i%32)
private def select_C001 (i : ℕ) : Array (PackedRow × ℕ) := page_C001 (i%32)
private def select_C002 (i : ℕ) : Array (PackedRow × ℕ) := page_C002 (i%32)
private def select_C003 (i : ℕ) : Array (PackedRow × ℕ) := page_C003 (i%32)
private def select_C004 (i : ℕ) : Array (PackedRow × ℕ) := page_C004 (i%32)
private def select_C005 (i : ℕ) : Array (PackedRow × ℕ) := page_C005 (i%32)
private def select_C006 (i : ℕ) : Array (PackedRow × ℕ) := page_C006 (i%32)
private def select_C007 (i : ℕ) : Array (PackedRow × ℕ) := page_C007 (i%32)
private def select_C008 (i : ℕ) : Array (PackedRow × ℕ) := page_C008 (i%32)
private def select_C009 (i : ℕ) : Array (PackedRow × ℕ) := page_C009 (i%32)
private def select_C010 (i : ℕ) : Array (PackedRow × ℕ) := page_C010 (i%32)
private def select_C011 (i : ℕ) : Array (PackedRow × ℕ) := page_C011 (i%32)
private def select_C012 (i : ℕ) : Array (PackedRow × ℕ) := page_C012 (i%32)
private def select_C013 (i : ℕ) : Array (PackedRow × ℕ) := page_C013 (i%32)
private def select_C014 (i : ℕ) : Array (PackedRow × ℕ) := page_C014 (i%32)
private def select_C015 (i : ℕ) : Array (PackedRow × ℕ) := page_C015 (i%32)
private def select_C016 (i : ℕ) : Array (PackedRow × ℕ) := page_C016 (i%32)
private def select_C017 (i : ℕ) : Array (PackedRow × ℕ) := page_C017 (i%32)
private def select_C018 (i : ℕ) : Array (PackedRow × ℕ) := page_C018 (i%32)
private def select_C019 (i : ℕ) : Array (PackedRow × ℕ) := page_C019 (i%32)
private def select_C020 (i : ℕ) : Array (PackedRow × ℕ) := page_C020 (i%32)
private def select_C021 (i : ℕ) : Array (PackedRow × ℕ) := page_C021 (i%32)
private def select_C022 (i : ℕ) : Array (PackedRow × ℕ) := page_C022 (i%32)
private def select_C023 (i : ℕ) : Array (PackedRow × ℕ) := page_C023 (i%32)
private def select_C024 (i : ℕ) : Array (PackedRow × ℕ) := page_C024 (i%32)
private def select_C025 (i : ℕ) : Array (PackedRow × ℕ) := page_C025 (i%32)
private def select_C026 (i : ℕ) : Array (PackedRow × ℕ) := page_C026 (i%32)
private def select_C027 (i : ℕ) : Array (PackedRow × ℕ) := page_C027 (i%32)
private def select_C028 (i : ℕ) : Array (PackedRow × ℕ) := page_C028 (i%32)
private def select_C029 (i : ℕ) : Array (PackedRow × ℕ) := page_C029 (i%32)
private def select_C030 (i : ℕ) : Array (PackedRow × ℕ) := page_C030 (i%32)
private def select_C031 (i : ℕ) : Array (PackedRow × ℕ) := page_C031 (i%32)
private def select_C032 (i : ℕ) : Array (PackedRow × ℕ) := page_C032 (i%32)
private def select_C033 (i : ℕ) : Array (PackedRow × ℕ) := page_C033 (i%32)
private def select_C034 (i : ℕ) : Array (PackedRow × ℕ) := page_C034 (i%32)
private def select_C035 (i : ℕ) : Array (PackedRow × ℕ) := page_C035 (i%32)
private def select_C036 (i : ℕ) : Array (PackedRow × ℕ) := page_C036 (i%32)
private def select_C037 (i : ℕ) : Array (PackedRow × ℕ) := page_C037 (i%32)
private def select_C038 (i : ℕ) : Array (PackedRow × ℕ) := page_C038 (i%32)
private def select_C039 (i : ℕ) : Array (PackedRow × ℕ) := page_C039 (i%32)
private def select_C040 (i : ℕ) : Array (PackedRow × ℕ) := page_C040 (i%32)
private def select_C041 (i : ℕ) : Array (PackedRow × ℕ) := page_C041 (i%32)
private def select_C042 (i : ℕ) : Array (PackedRow × ℕ) := page_C042 (i%32)
private def select_C043 (i : ℕ) : Array (PackedRow × ℕ) := page_C043 (i%32)
private def select_C044 (i : ℕ) : Array (PackedRow × ℕ) := page_C044 (i%32)
private def select_C045 (i : ℕ) : Array (PackedRow × ℕ) := page_C045 (i%32)
private def select_C046 (i : ℕ) : Array (PackedRow × ℕ) := page_C046 (i%32)
private def branches_0_2 (i : ℕ) : Array (PackedRow × ℕ) := if i < 32 then select_C000 i else select_C001 i
private def branches_3_5 (i : ℕ) : Array (PackedRow × ℕ) := if i < 128 then select_C003 i else select_C004 i
private def branches_2_5 (i : ℕ) : Array (PackedRow × ℕ) := if i < 96 then select_C002 i else branches_3_5 i
private def branches_0_5 (i : ℕ) : Array (PackedRow × ℕ) := if i < 64 then branches_0_2 i else branches_2_5 i
private def branches_6_8 (i : ℕ) : Array (PackedRow × ℕ) := if i < 224 then select_C006 i else select_C007 i
private def branches_5_8 (i : ℕ) : Array (PackedRow × ℕ) := if i < 192 then select_C005 i else branches_6_8 i
private def branches_9_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 320 then select_C009 i else select_C010 i
private def branches_8_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 288 then select_C008 i else branches_9_11 i
private def branches_5_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 256 then branches_5_8 i else branches_8_11 i
private def branches_0_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 160 then branches_0_5 i else branches_5_11 i
private def branches_12_14 (i : ℕ) : Array (PackedRow × ℕ) := if i < 416 then select_C012 i else select_C013 i
private def branches_11_14 (i : ℕ) : Array (PackedRow × ℕ) := if i < 384 then select_C011 i else branches_12_14 i
private def branches_15_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 512 then select_C015 i else select_C016 i
private def branches_14_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 480 then select_C014 i else branches_15_17 i
private def branches_11_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 448 then branches_11_14 i else branches_14_17 i
private def branches_18_20 (i : ℕ) : Array (PackedRow × ℕ) := if i < 608 then select_C018 i else select_C019 i
private def branches_17_20 (i : ℕ) : Array (PackedRow × ℕ) := if i < 576 then select_C017 i else branches_18_20 i
private def branches_21_23 (i : ℕ) : Array (PackedRow × ℕ) := if i < 704 then select_C021 i else select_C022 i
private def branches_20_23 (i : ℕ) : Array (PackedRow × ℕ) := if i < 672 then select_C020 i else branches_21_23 i
private def branches_17_23 (i : ℕ) : Array (PackedRow × ℕ) := if i < 640 then branches_17_20 i else branches_20_23 i
private def branches_11_23 (i : ℕ) : Array (PackedRow × ℕ) := if i < 544 then branches_11_17 i else branches_17_23 i
private def branches_0_23 (i : ℕ) : Array (PackedRow × ℕ) := if i < 352 then branches_0_11 i else branches_11_23 i
private def branches_24_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 800 then select_C024 i else select_C025 i
private def branches_23_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 768 then select_C023 i else branches_24_26 i
private def branches_27_29 (i : ℕ) : Array (PackedRow × ℕ) := if i < 896 then select_C027 i else select_C028 i
private def branches_26_29 (i : ℕ) : Array (PackedRow × ℕ) := if i < 864 then select_C026 i else branches_27_29 i
private def branches_23_29 (i : ℕ) : Array (PackedRow × ℕ) := if i < 832 then branches_23_26 i else branches_26_29 i
private def branches_30_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 992 then select_C030 i else select_C031 i
private def branches_29_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 960 then select_C029 i else branches_30_32 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1088 then select_C033 i else select_C034 i
private def branches_32_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1056 then select_C032 i else branches_33_35 i
private def branches_29_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1024 then branches_29_32 i else branches_32_35 i
private def branches_23_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 928 then branches_23_29 i else branches_29_35 i
private def branches_36_38 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1184 then select_C036 i else select_C037 i
private def branches_35_38 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1152 then select_C035 i else branches_36_38 i
private def branches_39_41 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1280 then select_C039 i else select_C040 i
private def branches_38_41 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1248 then select_C038 i else branches_39_41 i
private def branches_35_41 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1216 then branches_35_38 i else branches_38_41 i
private def branches_42_44 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1376 then select_C042 i else select_C043 i
private def branches_41_44 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1344 then select_C041 i else branches_42_44 i
private def branches_45_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1472 then select_C045 i else select_C046 i
private def branches_44_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1440 then select_C044 i else branches_45_47 i
private def branches_41_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1408 then branches_41_44 i else branches_44_47 i
private def branches_35_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1312 then branches_35_41 i else branches_41_47 i
private def branches_23_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1120 then branches_23_35 i else branches_35_47 i
private def branches_0_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 736 then branches_0_23 i else branches_23_47 i

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_47 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 20679

end BFAsymptotic.ExactNode.CachedNode11
