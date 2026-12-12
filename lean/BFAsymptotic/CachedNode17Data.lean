import BFAsymptotic.CachedNode17Data.C000
import BFAsymptotic.CachedNode17Data.C001
import BFAsymptotic.CachedNode17Data.C002
import BFAsymptotic.CachedNode17Data.C003
import BFAsymptotic.CachedNode17Data.C004
import BFAsymptotic.CachedNode17Data.C005
import BFAsymptotic.CachedNode17Data.C006
import BFAsymptotic.CachedNode17Data.C007
import BFAsymptotic.CachedNode17Data.C008
import BFAsymptotic.CachedNode17Data.C009
import BFAsymptotic.CachedNode17Data.C010
import BFAsymptotic.CachedNode17Data.C011
import BFAsymptotic.CachedNode17Data.C012
import BFAsymptotic.CachedNode17Data.C013
import BFAsymptotic.CachedNode17Data.C014
import BFAsymptotic.CachedNode17Data.C015
import BFAsymptotic.CachedNode17Data.C016
import BFAsymptotic.CachedNode17Data.C017
import BFAsymptotic.CachedNode17Data.C018
import BFAsymptotic.CachedNode17Data.C019
import BFAsymptotic.CachedNode17Data.C020
import BFAsymptotic.CachedNode17Data.C021
import BFAsymptotic.CachedNode17Data.C022
import BFAsymptotic.CachedNode17Data.C023
import BFAsymptotic.CachedNode17Data.C024
import BFAsymptotic.CachedNode17Data.C025
import BFAsymptotic.CachedNode17Data.C026
import BFAsymptotic.CachedNode17Data.C027
import BFAsymptotic.CachedNode17Data.C028
import BFAsymptotic.CachedNode17Data.C029
import BFAsymptotic.CachedNode17Data.C030
import BFAsymptotic.CachedNode17Data.C031
import BFAsymptotic.CachedNode17Data.C032
import BFAsymptotic.CachedNode17Data.C033
import BFAsymptotic.CachedNode17Data.C034
import BFAsymptotic.CachedNode17Data.C035
import BFAsymptotic.CachedNode17Data.C036
import BFAsymptotic.CachedNode17Data.C037
import BFAsymptotic.CachedNode17Data.C038
import BFAsymptotic.CachedNode17Data.C039
import BFAsymptotic.CachedNode17Data.C040
import BFAsymptotic.CachedNode17Data.C041
import BFAsymptotic.CachedNode17Data.C042
import BFAsymptotic.CachedNode17Data.C043
import BFAsymptotic.CachedNode17Data.C044
import BFAsymptotic.CachedNode17Data.C045
import BFAsymptotic.CachedNode17Data.C046
import BFAsymptotic.CachedNode17Data.C047
import BFAsymptotic.CachedNode17Data.C048
import BFAsymptotic.CachedNode17Data.C049
import BFAsymptotic.CachedNode17Data.C050
import BFAsymptotic.CachedNode17Data.C051
import BFAsymptotic.CachedNode17Data.C052
import BFAsymptotic.CachedNode17Data.C053
import BFAsymptotic.CachedNode17Data.C054
import BFAsymptotic.CachedNode17Data.C055
import BFAsymptotic.CachedNode17Data.C056
import BFAsymptotic.CachedNode17Data.C057
import BFAsymptotic.CachedNode17Data.C058
import BFAsymptotic.CachedNode17Data.C059
import BFAsymptotic.CachedNode17Data.C060
import BFAsymptotic.CachedNode17Data.C061
import BFAsymptotic.CachedNode17Data.C062
import BFAsymptotic.CachedNode17Data.C063
import BFAsymptotic.CachedNode17Data.C064
import BFAsymptotic.CachedNode17Data.C065
import BFAsymptotic.CachedNode17Data.C066
import BFAsymptotic.CachedNode17Data.C067
import BFAsymptotic.CachedNode17Data.C068
import BFAsymptotic.CachedNode17Data.C069
import BFAsymptotic.CachedNode17Data.C070
import BFAsymptotic.CachedNode17Data.C071
import BFAsymptotic.CachedNode17Data.C072
import BFAsymptotic.CachedNode17Data.C073
import BFAsymptotic.CachedNode17Data.C074
import BFAsymptotic.CachedNode17Data.C075
import BFAsymptotic.CachedNode17Data.C076
import BFAsymptotic.CachedNode17Data.C077
import BFAsymptotic.CachedNode17Data.C078
import BFAsymptotic.CachedNode17Data.C079
import BFAsymptotic.CachedNode17Data.C080
import BFAsymptotic.CachedNode17Data.C081
import BFAsymptotic.CachedNode17Data.C082

namespace BFAsymptotic.ExactNode.CachedNode17
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private def select_C000 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C000 (i%64)
private def select_C001 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C001 (i%64)
private def select_C002 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C002 (i%64)
private def select_C003 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C003 (i%64)
private def select_C004 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C004 (i%64)
private def select_C005 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C005 (i%64)
private def select_C006 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C006 (i%64)
private def select_C007 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C007 (i%64)
private def select_C008 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C008 (i%64)
private def select_C009 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C009 (i%64)
private def select_C010 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C010 (i%64)
private def select_C011 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C011 (i%64)
private def select_C012 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C012 (i%64)
private def select_C013 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C013 (i%64)
private def select_C014 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C014 (i%64)
private def select_C015 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C015 (i%64)
private def select_C016 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C016 (i%64)
private def select_C017 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C017 (i%64)
private def select_C018 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C018 (i%64)
private def select_C019 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C019 (i%64)
private def select_C020 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C020 (i%64)
private def select_C021 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C021 (i%64)
private def select_C022 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C022 (i%64)
private def select_C023 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C023 (i%64)
private def select_C024 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C024 (i%64)
private def select_C025 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C025 (i%64)
private def select_C026 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C026 (i%64)
private def select_C027 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C027 (i%64)
private def select_C028 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C028 (i%64)
private def select_C029 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C029 (i%64)
private def select_C030 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C030 (i%64)
private def select_C031 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C031 (i%64)
private def select_C032 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C032 (i%64)
private def select_C033 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C033 (i%64)
private def select_C034 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C034 (i%64)
private def select_C035 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C035 (i%64)
private def select_C036 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C036 (i%64)
private def select_C037 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C037 (i%64)
private def select_C038 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C038 (i%64)
private def select_C039 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C039 (i%64)
private def select_C040 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C040 (i%64)
private def select_C041 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C041 (i%64)
private def select_C042 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C042 (i%64)
private def select_C043 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C043 (i%64)
private def select_C044 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C044 (i%64)
private def select_C045 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C045 (i%64)
private def select_C046 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C046 (i%64)
private def select_C047 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C047 (i%64)
private def select_C048 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C048 (i%64)
private def select_C049 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C049 (i%64)
private def select_C050 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C050 (i%64)
private def select_C051 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C051 (i%64)
private def select_C052 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C052 (i%64)
private def select_C053 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C053 (i%64)
private def select_C054 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C054 (i%64)
private def select_C055 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C055 (i%64)
private def select_C056 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C056 (i%64)
private def select_C057 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C057 (i%64)
private def select_C058 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C058 (i%64)
private def select_C059 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C059 (i%64)
private def select_C060 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C060 (i%64)
private def select_C061 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C061 (i%64)
private def select_C062 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C062 (i%64)
private def select_C063 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C063 (i%64)
private def select_C064 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C064 (i%64)
private def select_C065 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C065 (i%64)
private def select_C066 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C066 (i%64)
private def select_C067 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C067 (i%64)
private def select_C068 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C068 (i%64)
private def select_C069 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C069 (i%64)
private def select_C070 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C070 (i%64)
private def select_C071 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C071 (i%64)
private def select_C072 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C072 (i%64)
private def select_C073 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C073 (i%64)
private def select_C074 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C074 (i%64)
private def select_C075 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C075 (i%64)
private def select_C076 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C076 (i%64)
private def select_C077 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C077 (i%64)
private def select_C078 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C078 (i%64)
private def select_C079 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C079 (i%64)
private def select_C080 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C080 (i%64)
private def select_C081 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C081 (i%64)
private def select_C082 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C082 (i%64)
private def branches_0_2 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 64 then select_C000 i else select_C001 i
private def branches_3_5 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 256 then select_C003 i else select_C004 i
private def branches_2_5 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 192 then select_C002 i else branches_3_5 i
private def branches_0_5 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 128 then branches_0_2 i else branches_2_5 i
private def branches_5_7 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 384 then select_C005 i else select_C006 i
private def branches_8_10 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 576 then select_C008 i else select_C009 i
private def branches_7_10 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 512 then select_C007 i else branches_8_10 i
private def branches_5_10 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 448 then branches_5_7 i else branches_7_10 i
private def branches_0_10 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 320 then branches_0_5 i else branches_5_10 i
private def branches_10_12 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 704 then select_C010 i else select_C011 i
private def branches_13_15 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 896 then select_C013 i else select_C014 i
private def branches_12_15 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 832 then select_C012 i else branches_13_15 i
private def branches_10_15 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 768 then branches_10_12 i else branches_12_15 i
private def branches_15_17 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1024 then select_C015 i else select_C016 i
private def branches_18_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1216 then select_C018 i else select_C019 i
private def branches_17_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1152 then select_C017 i else branches_18_20 i
private def branches_15_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1088 then branches_15_17 i else branches_17_20 i
private def branches_10_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 960 then branches_10_15 i else branches_15_20 i
private def branches_0_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 640 then branches_0_10 i else branches_10_20 i
private def branches_20_22 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1344 then select_C020 i else select_C021 i
private def branches_23_25 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1536 then select_C023 i else select_C024 i
private def branches_22_25 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1472 then select_C022 i else branches_23_25 i
private def branches_20_25 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1408 then branches_20_22 i else branches_22_25 i
private def branches_25_27 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1664 then select_C025 i else select_C026 i
private def branches_28_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1856 then select_C028 i else select_C029 i
private def branches_27_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1792 then select_C027 i else branches_28_30 i
private def branches_25_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1728 then branches_25_27 i else branches_27_30 i
private def branches_20_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1600 then branches_20_25 i else branches_25_30 i
private def branches_30_32 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1984 then select_C030 i else select_C031 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2176 then select_C033 i else select_C034 i
private def branches_32_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2112 then select_C032 i else branches_33_35 i
private def branches_30_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2048 then branches_30_32 i else branches_32_35 i
private def branches_36_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2368 then select_C036 i else select_C037 i
private def branches_35_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2304 then select_C035 i else branches_36_38 i
private def branches_39_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2560 then select_C039 i else select_C040 i
private def branches_38_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2496 then select_C038 i else branches_39_41 i
private def branches_35_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2432 then branches_35_38 i else branches_38_41 i
private def branches_30_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2240 then branches_30_35 i else branches_35_41 i
private def branches_20_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1920 then branches_20_30 i else branches_30_41 i
private def branches_0_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1280 then branches_0_20 i else branches_20_41 i
private def branches_41_43 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2688 then select_C041 i else select_C042 i
private def branches_44_46 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2880 then select_C044 i else select_C045 i
private def branches_43_46 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2816 then select_C043 i else branches_44_46 i
private def branches_41_46 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2752 then branches_41_43 i else branches_43_46 i
private def branches_46_48 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3008 then select_C046 i else select_C047 i
private def branches_49_51 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3200 then select_C049 i else select_C050 i
private def branches_48_51 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3136 then select_C048 i else branches_49_51 i
private def branches_46_51 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3072 then branches_46_48 i else branches_48_51 i
private def branches_41_51 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2944 then branches_41_46 i else branches_46_51 i
private def branches_51_53 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3328 then select_C051 i else select_C052 i
private def branches_54_56 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3520 then select_C054 i else select_C055 i
private def branches_53_56 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3456 then select_C053 i else branches_54_56 i
private def branches_51_56 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3392 then branches_51_53 i else branches_53_56 i
private def branches_57_59 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3712 then select_C057 i else select_C058 i
private def branches_56_59 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3648 then select_C056 i else branches_57_59 i
private def branches_60_62 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3904 then select_C060 i else select_C061 i
private def branches_59_62 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3840 then select_C059 i else branches_60_62 i
private def branches_56_62 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3776 then branches_56_59 i else branches_59_62 i
private def branches_51_62 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3584 then branches_51_56 i else branches_56_62 i
private def branches_41_62 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3264 then branches_41_51 i else branches_51_62 i
private def branches_62_64 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4032 then select_C062 i else select_C063 i
private def branches_65_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4224 then select_C065 i else select_C066 i
private def branches_64_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4160 then select_C064 i else branches_65_67 i
private def branches_62_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4096 then branches_62_64 i else branches_64_67 i
private def branches_67_69 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4352 then select_C067 i else select_C068 i
private def branches_70_72 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4544 then select_C070 i else select_C071 i
private def branches_69_72 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4480 then select_C069 i else branches_70_72 i
private def branches_67_72 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4416 then branches_67_69 i else branches_69_72 i
private def branches_62_72 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4288 then branches_62_67 i else branches_67_72 i
private def branches_72_74 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4672 then select_C072 i else select_C073 i
private def branches_75_77 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4864 then select_C075 i else select_C076 i
private def branches_74_77 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4800 then select_C074 i else branches_75_77 i
private def branches_72_77 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4736 then branches_72_74 i else branches_74_77 i
private def branches_78_80 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5056 then select_C078 i else select_C079 i
private def branches_77_80 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4992 then select_C077 i else branches_78_80 i
private def branches_81_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5248 then select_C081 i else select_C082 i
private def branches_80_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5184 then select_C080 i else branches_81_83 i
private def branches_77_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5120 then branches_77_80 i else branches_80_83 i
private def branches_72_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4928 then branches_72_77 i else branches_77_83 i
private def branches_62_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4608 then branches_62_72 i else branches_72_83 i
private def branches_41_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3968 then branches_41_62 i else branches_62_83 i
private def branches_0_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2624 then branches_0_41 i else branches_41_83 i

def packedAt (i : ℕ) : PackedRow × ℕ × ℕ := ((branches_0_83 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2.1
def budget (i : ℕ) : ℕ := (packedAt i).2.2
abbrev numRows : ℕ := 74348

end BFAsymptotic.ExactNode.CachedNode17
