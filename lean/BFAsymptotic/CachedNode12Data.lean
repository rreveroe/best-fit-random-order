import BFAsymptotic.CachedNode12Data.C000
import BFAsymptotic.CachedNode12Data.C001
import BFAsymptotic.CachedNode12Data.C002
import BFAsymptotic.CachedNode12Data.C003
import BFAsymptotic.CachedNode12Data.C004
import BFAsymptotic.CachedNode12Data.C005
import BFAsymptotic.CachedNode12Data.C006
import BFAsymptotic.CachedNode12Data.C007
import BFAsymptotic.CachedNode12Data.C008
import BFAsymptotic.CachedNode12Data.C009
import BFAsymptotic.CachedNode12Data.C010
import BFAsymptotic.CachedNode12Data.C011
import BFAsymptotic.CachedNode12Data.C012
import BFAsymptotic.CachedNode12Data.C013
import BFAsymptotic.CachedNode12Data.C014
import BFAsymptotic.CachedNode12Data.C015
import BFAsymptotic.CachedNode12Data.C016
import BFAsymptotic.CachedNode12Data.C017
import BFAsymptotic.CachedNode12Data.C018
import BFAsymptotic.CachedNode12Data.C019
import BFAsymptotic.CachedNode12Data.C020
import BFAsymptotic.CachedNode12Data.C021
import BFAsymptotic.CachedNode12Data.C022
import BFAsymptotic.CachedNode12Data.C023
import BFAsymptotic.CachedNode12Data.C024
import BFAsymptotic.CachedNode12Data.C025
import BFAsymptotic.CachedNode12Data.C026
import BFAsymptotic.CachedNode12Data.C027
import BFAsymptotic.CachedNode12Data.C028
import BFAsymptotic.CachedNode12Data.C029
import BFAsymptotic.CachedNode12Data.C030
import BFAsymptotic.CachedNode12Data.C031
import BFAsymptotic.CachedNode12Data.C032
import BFAsymptotic.CachedNode12Data.C033
import BFAsymptotic.CachedNode12Data.C034
import BFAsymptotic.CachedNode12Data.C035
import BFAsymptotic.CachedNode12Data.C036
import BFAsymptotic.CachedNode12Data.C037
import BFAsymptotic.CachedNode12Data.C038
import BFAsymptotic.CachedNode12Data.C039
import BFAsymptotic.CachedNode12Data.C040
import BFAsymptotic.CachedNode12Data.C041
import BFAsymptotic.CachedNode12Data.C042
import BFAsymptotic.CachedNode12Data.C043
import BFAsymptotic.CachedNode12Data.C044
import BFAsymptotic.CachedNode12Data.C045
import BFAsymptotic.CachedNode12Data.C046
import BFAsymptotic.CachedNode12Data.C047
import BFAsymptotic.CachedNode12Data.C048
import BFAsymptotic.CachedNode12Data.C049
import BFAsymptotic.CachedNode12Data.C050
import BFAsymptotic.CachedNode12Data.C051
import BFAsymptotic.CachedNode12Data.C052
import BFAsymptotic.CachedNode12Data.C053
import BFAsymptotic.CachedNode12Data.C054
import BFAsymptotic.CachedNode12Data.C055
import BFAsymptotic.CachedNode12Data.C056
import BFAsymptotic.CachedNode12Data.C057
import BFAsymptotic.CachedNode12Data.C058
import BFAsymptotic.CachedNode12Data.C059

namespace BFAsymptotic.ExactNode.CachedNode12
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
private def select_C047 (i : ℕ) : Array (PackedRow × ℕ) := page_C047 (i%32)
private def select_C048 (i : ℕ) : Array (PackedRow × ℕ) := page_C048 (i%32)
private def select_C049 (i : ℕ) : Array (PackedRow × ℕ) := page_C049 (i%32)
private def select_C050 (i : ℕ) : Array (PackedRow × ℕ) := page_C050 (i%32)
private def select_C051 (i : ℕ) : Array (PackedRow × ℕ) := page_C051 (i%32)
private def select_C052 (i : ℕ) : Array (PackedRow × ℕ) := page_C052 (i%32)
private def select_C053 (i : ℕ) : Array (PackedRow × ℕ) := page_C053 (i%32)
private def select_C054 (i : ℕ) : Array (PackedRow × ℕ) := page_C054 (i%32)
private def select_C055 (i : ℕ) : Array (PackedRow × ℕ) := page_C055 (i%32)
private def select_C056 (i : ℕ) : Array (PackedRow × ℕ) := page_C056 (i%32)
private def select_C057 (i : ℕ) : Array (PackedRow × ℕ) := page_C057 (i%32)
private def select_C058 (i : ℕ) : Array (PackedRow × ℕ) := page_C058 (i%32)
private def select_C059 (i : ℕ) : Array (PackedRow × ℕ) := page_C059 (i%32)
private def branches_1_3 (i : ℕ) : Array (PackedRow × ℕ) := if i < 64 then select_C001 i else select_C002 i
private def branches_0_3 (i : ℕ) : Array (PackedRow × ℕ) := if i < 32 then select_C000 i else branches_1_3 i
private def branches_3_5 (i : ℕ) : Array (PackedRow × ℕ) := if i < 128 then select_C003 i else select_C004 i
private def branches_5_7 (i : ℕ) : Array (PackedRow × ℕ) := if i < 192 then select_C005 i else select_C006 i
private def branches_3_7 (i : ℕ) : Array (PackedRow × ℕ) := if i < 160 then branches_3_5 i else branches_5_7 i
private def branches_0_7 (i : ℕ) : Array (PackedRow × ℕ) := if i < 96 then branches_0_3 i else branches_3_7 i
private def branches_7_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 256 then select_C007 i else select_C008 i
private def branches_9_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 320 then select_C009 i else select_C010 i
private def branches_7_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 288 then branches_7_9 i else branches_9_11 i
private def branches_11_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 384 then select_C011 i else select_C012 i
private def branches_13_15 (i : ℕ) : Array (PackedRow × ℕ) := if i < 448 then select_C013 i else select_C014 i
private def branches_11_15 (i : ℕ) : Array (PackedRow × ℕ) := if i < 416 then branches_11_13 i else branches_13_15 i
private def branches_7_15 (i : ℕ) : Array (PackedRow × ℕ) := if i < 352 then branches_7_11 i else branches_11_15 i
private def branches_0_15 (i : ℕ) : Array (PackedRow × ℕ) := if i < 224 then branches_0_7 i else branches_7_15 i
private def branches_16_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 544 then select_C016 i else select_C017 i
private def branches_15_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 512 then select_C015 i else branches_16_18 i
private def branches_18_20 (i : ℕ) : Array (PackedRow × ℕ) := if i < 608 then select_C018 i else select_C019 i
private def branches_20_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 672 then select_C020 i else select_C021 i
private def branches_18_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 640 then branches_18_20 i else branches_20_22 i
private def branches_15_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 576 then branches_15_18 i else branches_18_22 i
private def branches_22_24 (i : ℕ) : Array (PackedRow × ℕ) := if i < 736 then select_C022 i else select_C023 i
private def branches_24_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 800 then select_C024 i else select_C025 i
private def branches_22_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 768 then branches_22_24 i else branches_24_26 i
private def branches_26_28 (i : ℕ) : Array (PackedRow × ℕ) := if i < 864 then select_C026 i else select_C027 i
private def branches_28_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 928 then select_C028 i else select_C029 i
private def branches_26_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 896 then branches_26_28 i else branches_28_30 i
private def branches_22_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 832 then branches_22_26 i else branches_26_30 i
private def branches_15_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 704 then branches_15_22 i else branches_22_30 i
private def branches_0_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 480 then branches_0_15 i else branches_15_30 i
private def branches_31_33 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1024 then select_C031 i else select_C032 i
private def branches_30_33 (i : ℕ) : Array (PackedRow × ℕ) := if i < 992 then select_C030 i else branches_31_33 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1088 then select_C033 i else select_C034 i
private def branches_35_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1152 then select_C035 i else select_C036 i
private def branches_33_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1120 then branches_33_35 i else branches_35_37 i
private def branches_30_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1056 then branches_30_33 i else branches_33_37 i
private def branches_37_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1216 then select_C037 i else select_C038 i
private def branches_39_41 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1280 then select_C039 i else select_C040 i
private def branches_37_41 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1248 then branches_37_39 i else branches_39_41 i
private def branches_41_43 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1344 then select_C041 i else select_C042 i
private def branches_43_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1408 then select_C043 i else select_C044 i
private def branches_41_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1376 then branches_41_43 i else branches_43_45 i
private def branches_37_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1312 then branches_37_41 i else branches_41_45 i
private def branches_30_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1184 then branches_30_37 i else branches_37_45 i
private def branches_46_48 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1504 then select_C046 i else select_C047 i
private def branches_45_48 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1472 then select_C045 i else branches_46_48 i
private def branches_48_50 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1568 then select_C048 i else select_C049 i
private def branches_50_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1632 then select_C050 i else select_C051 i
private def branches_48_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1600 then branches_48_50 i else branches_50_52 i
private def branches_45_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1536 then branches_45_48 i else branches_48_52 i
private def branches_52_54 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1696 then select_C052 i else select_C053 i
private def branches_54_56 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1760 then select_C054 i else select_C055 i
private def branches_52_56 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1728 then branches_52_54 i else branches_54_56 i
private def branches_56_58 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1824 then select_C056 i else select_C057 i
private def branches_58_60 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1888 then select_C058 i else select_C059 i
private def branches_56_60 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1856 then branches_56_58 i else branches_58_60 i
private def branches_52_60 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1792 then branches_52_56 i else branches_56_60 i
private def branches_45_60 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1664 then branches_45_52 i else branches_52_60 i
private def branches_30_60 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1440 then branches_30_45 i else branches_45_60 i
private def branches_0_60 (i : ℕ) : Array (PackedRow × ℕ) := if i < 960 then branches_0_30 i else branches_30_60 i

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_60 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 26663

end BFAsymptotic.ExactNode.CachedNode12
