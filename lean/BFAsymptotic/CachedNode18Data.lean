import BFAsymptotic.CachedNode18Data.C000
import BFAsymptotic.CachedNode18Data.C001
import BFAsymptotic.CachedNode18Data.C002
import BFAsymptotic.CachedNode18Data.C003
import BFAsymptotic.CachedNode18Data.C004
import BFAsymptotic.CachedNode18Data.C005
import BFAsymptotic.CachedNode18Data.C006
import BFAsymptotic.CachedNode18Data.C007
import BFAsymptotic.CachedNode18Data.C008
import BFAsymptotic.CachedNode18Data.C009
import BFAsymptotic.CachedNode18Data.C010
import BFAsymptotic.CachedNode18Data.C011
import BFAsymptotic.CachedNode18Data.C012
import BFAsymptotic.CachedNode18Data.C013
import BFAsymptotic.CachedNode18Data.C014
import BFAsymptotic.CachedNode18Data.C015
import BFAsymptotic.CachedNode18Data.C016
import BFAsymptotic.CachedNode18Data.C017
import BFAsymptotic.CachedNode18Data.C018
import BFAsymptotic.CachedNode18Data.C019
import BFAsymptotic.CachedNode18Data.C020
import BFAsymptotic.CachedNode18Data.C021
import BFAsymptotic.CachedNode18Data.C022
import BFAsymptotic.CachedNode18Data.C023
import BFAsymptotic.CachedNode18Data.C024
import BFAsymptotic.CachedNode18Data.C025
import BFAsymptotic.CachedNode18Data.C026
import BFAsymptotic.CachedNode18Data.C027
import BFAsymptotic.CachedNode18Data.C028
import BFAsymptotic.CachedNode18Data.C029
import BFAsymptotic.CachedNode18Data.C030
import BFAsymptotic.CachedNode18Data.C031
import BFAsymptotic.CachedNode18Data.C032
import BFAsymptotic.CachedNode18Data.C033
import BFAsymptotic.CachedNode18Data.C034
import BFAsymptotic.CachedNode18Data.C035
import BFAsymptotic.CachedNode18Data.C036
import BFAsymptotic.CachedNode18Data.C037
import BFAsymptotic.CachedNode18Data.C038
import BFAsymptotic.CachedNode18Data.C039
import BFAsymptotic.CachedNode18Data.C040
import BFAsymptotic.CachedNode18Data.C041
import BFAsymptotic.CachedNode18Data.C042
import BFAsymptotic.CachedNode18Data.C043
import BFAsymptotic.CachedNode18Data.C044
import BFAsymptotic.CachedNode18Data.C045
import BFAsymptotic.CachedNode18Data.C046
import BFAsymptotic.CachedNode18Data.C047
import BFAsymptotic.CachedNode18Data.C048
import BFAsymptotic.CachedNode18Data.C049
import BFAsymptotic.CachedNode18Data.C050
import BFAsymptotic.CachedNode18Data.C051
import BFAsymptotic.CachedNode18Data.C052
import BFAsymptotic.CachedNode18Data.C053
import BFAsymptotic.CachedNode18Data.C054
import BFAsymptotic.CachedNode18Data.C055
import BFAsymptotic.CachedNode18Data.C056
import BFAsymptotic.CachedNode18Data.C057
import BFAsymptotic.CachedNode18Data.C058
import BFAsymptotic.CachedNode18Data.C059
import BFAsymptotic.CachedNode18Data.C060
import BFAsymptotic.CachedNode18Data.C061
import BFAsymptotic.CachedNode18Data.C062
import BFAsymptotic.CachedNode18Data.C063
import BFAsymptotic.CachedNode18Data.C064
import BFAsymptotic.CachedNode18Data.C065
import BFAsymptotic.CachedNode18Data.C066
import BFAsymptotic.CachedNode18Data.C067
import BFAsymptotic.CachedNode18Data.C068
import BFAsymptotic.CachedNode18Data.C069
import BFAsymptotic.CachedNode18Data.C070
import BFAsymptotic.CachedNode18Data.C071
import BFAsymptotic.CachedNode18Data.C072
import BFAsymptotic.CachedNode18Data.C073
import BFAsymptotic.CachedNode18Data.C074
import BFAsymptotic.CachedNode18Data.C075
import BFAsymptotic.CachedNode18Data.C076
import BFAsymptotic.CachedNode18Data.C077
import BFAsymptotic.CachedNode18Data.C078
import BFAsymptotic.CachedNode18Data.C079
import BFAsymptotic.CachedNode18Data.C080
import BFAsymptotic.CachedNode18Data.C081
import BFAsymptotic.CachedNode18Data.C082
import BFAsymptotic.CachedNode18Data.C083
import BFAsymptotic.CachedNode18Data.C084
import BFAsymptotic.CachedNode18Data.C085
import BFAsymptotic.CachedNode18Data.C086
import BFAsymptotic.CachedNode18Data.C087
import BFAsymptotic.CachedNode18Data.C088
import BFAsymptotic.CachedNode18Data.C089
import BFAsymptotic.CachedNode18Data.C090
import BFAsymptotic.CachedNode18Data.C091
import BFAsymptotic.CachedNode18Data.C092
import BFAsymptotic.CachedNode18Data.C093
import BFAsymptotic.CachedNode18Data.C094
import BFAsymptotic.CachedNode18Data.C095
import BFAsymptotic.CachedNode18Data.C096
import BFAsymptotic.CachedNode18Data.C097
import BFAsymptotic.CachedNode18Data.C098

namespace BFAsymptotic.ExactNode.CachedNode18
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
private def select_C083 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C083 (i%64)
private def select_C084 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C084 (i%64)
private def select_C085 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C085 (i%64)
private def select_C086 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C086 (i%64)
private def select_C087 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C087 (i%64)
private def select_C088 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C088 (i%64)
private def select_C089 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C089 (i%64)
private def select_C090 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C090 (i%64)
private def select_C091 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C091 (i%64)
private def select_C092 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C092 (i%64)
private def select_C093 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C093 (i%64)
private def select_C094 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C094 (i%64)
private def select_C095 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C095 (i%64)
private def select_C096 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C096 (i%64)
private def select_C097 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C097 (i%64)
private def select_C098 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C098 (i%64)
private def branches_1_3 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 128 then select_C001 i else select_C002 i
private def branches_0_3 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 64 then select_C000 i else branches_1_3 i
private def branches_4_6 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 320 then select_C004 i else select_C005 i
private def branches_3_6 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 256 then select_C003 i else branches_4_6 i
private def branches_0_6 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 192 then branches_0_3 i else branches_3_6 i
private def branches_7_9 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 512 then select_C007 i else select_C008 i
private def branches_6_9 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 448 then select_C006 i else branches_7_9 i
private def branches_10_12 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 704 then select_C010 i else select_C011 i
private def branches_9_12 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 640 then select_C009 i else branches_10_12 i
private def branches_6_12 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 576 then branches_6_9 i else branches_9_12 i
private def branches_0_12 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 384 then branches_0_6 i else branches_6_12 i
private def branches_13_15 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 896 then select_C013 i else select_C014 i
private def branches_12_15 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 832 then select_C012 i else branches_13_15 i
private def branches_16_18 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1088 then select_C016 i else select_C017 i
private def branches_15_18 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1024 then select_C015 i else branches_16_18 i
private def branches_12_18 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 960 then branches_12_15 i else branches_15_18 i
private def branches_19_21 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1280 then select_C019 i else select_C020 i
private def branches_18_21 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1216 then select_C018 i else branches_19_21 i
private def branches_22_24 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1472 then select_C022 i else select_C023 i
private def branches_21_24 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1408 then select_C021 i else branches_22_24 i
private def branches_18_24 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1344 then branches_18_21 i else branches_21_24 i
private def branches_12_24 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1152 then branches_12_18 i else branches_18_24 i
private def branches_0_24 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 768 then branches_0_12 i else branches_12_24 i
private def branches_25_27 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1664 then select_C025 i else select_C026 i
private def branches_24_27 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1600 then select_C024 i else branches_25_27 i
private def branches_28_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1856 then select_C028 i else select_C029 i
private def branches_27_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1792 then select_C027 i else branches_28_30 i
private def branches_24_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1728 then branches_24_27 i else branches_27_30 i
private def branches_31_33 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2048 then select_C031 i else select_C032 i
private def branches_30_33 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1984 then select_C030 i else branches_31_33 i
private def branches_34_36 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2240 then select_C034 i else select_C035 i
private def branches_33_36 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2176 then select_C033 i else branches_34_36 i
private def branches_30_36 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2112 then branches_30_33 i else branches_33_36 i
private def branches_24_36 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1920 then branches_24_30 i else branches_30_36 i
private def branches_37_39 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2432 then select_C037 i else select_C038 i
private def branches_36_39 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2368 then select_C036 i else branches_37_39 i
private def branches_40_42 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2624 then select_C040 i else select_C041 i
private def branches_39_42 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2560 then select_C039 i else branches_40_42 i
private def branches_36_42 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2496 then branches_36_39 i else branches_39_42 i
private def branches_43_45 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2816 then select_C043 i else select_C044 i
private def branches_42_45 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2752 then select_C042 i else branches_43_45 i
private def branches_45_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2944 then select_C045 i else select_C046 i
private def branches_47_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3072 then select_C047 i else select_C048 i
private def branches_45_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3008 then branches_45_47 i else branches_47_49 i
private def branches_42_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2880 then branches_42_45 i else branches_45_49 i
private def branches_36_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2688 then branches_36_42 i else branches_42_49 i
private def branches_24_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2304 then branches_24_36 i else branches_36_49 i
private def branches_0_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1536 then branches_0_24 i else branches_24_49 i
private def branches_50_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3264 then select_C050 i else select_C051 i
private def branches_49_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3200 then select_C049 i else branches_50_52 i
private def branches_53_55 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3456 then select_C053 i else select_C054 i
private def branches_52_55 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3392 then select_C052 i else branches_53_55 i
private def branches_49_55 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3328 then branches_49_52 i else branches_52_55 i
private def branches_56_58 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3648 then select_C056 i else select_C057 i
private def branches_55_58 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3584 then select_C055 i else branches_56_58 i
private def branches_59_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3840 then select_C059 i else select_C060 i
private def branches_58_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3776 then select_C058 i else branches_59_61 i
private def branches_55_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3712 then branches_55_58 i else branches_58_61 i
private def branches_49_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3520 then branches_49_55 i else branches_55_61 i
private def branches_62_64 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4032 then select_C062 i else select_C063 i
private def branches_61_64 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3968 then select_C061 i else branches_62_64 i
private def branches_65_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4224 then select_C065 i else select_C066 i
private def branches_64_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4160 then select_C064 i else branches_65_67 i
private def branches_61_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4096 then branches_61_64 i else branches_64_67 i
private def branches_68_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4416 then select_C068 i else select_C069 i
private def branches_67_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4352 then select_C067 i else branches_68_70 i
private def branches_70_72 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4544 then select_C070 i else select_C071 i
private def branches_72_74 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4672 then select_C072 i else select_C073 i
private def branches_70_74 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4608 then branches_70_72 i else branches_72_74 i
private def branches_67_74 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4480 then branches_67_70 i else branches_70_74 i
private def branches_61_74 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4288 then branches_61_67 i else branches_67_74 i
private def branches_49_74 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3904 then branches_49_61 i else branches_61_74 i
private def branches_75_77 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4864 then select_C075 i else select_C076 i
private def branches_74_77 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4800 then select_C074 i else branches_75_77 i
private def branches_78_80 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5056 then select_C078 i else select_C079 i
private def branches_77_80 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4992 then select_C077 i else branches_78_80 i
private def branches_74_80 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4928 then branches_74_77 i else branches_77_80 i
private def branches_81_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5248 then select_C081 i else select_C082 i
private def branches_80_83 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5184 then select_C080 i else branches_81_83 i
private def branches_84_86 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5440 then select_C084 i else select_C085 i
private def branches_83_86 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5376 then select_C083 i else branches_84_86 i
private def branches_80_86 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5312 then branches_80_83 i else branches_83_86 i
private def branches_74_86 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5120 then branches_74_80 i else branches_80_86 i
private def branches_87_89 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5632 then select_C087 i else select_C088 i
private def branches_86_89 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5568 then select_C086 i else branches_87_89 i
private def branches_90_92 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5824 then select_C090 i else select_C091 i
private def branches_89_92 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5760 then select_C089 i else branches_90_92 i
private def branches_86_92 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5696 then branches_86_89 i else branches_89_92 i
private def branches_93_95 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 6016 then select_C093 i else select_C094 i
private def branches_92_95 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5952 then select_C092 i else branches_93_95 i
private def branches_95_97 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 6144 then select_C095 i else select_C096 i
private def branches_97_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 6272 then select_C097 i else select_C098 i
private def branches_95_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 6208 then branches_95_97 i else branches_97_99 i
private def branches_92_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 6080 then branches_92_95 i else branches_95_99 i
private def branches_86_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5888 then branches_86_92 i else branches_92_99 i
private def branches_74_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 5504 then branches_74_86 i else branches_86_99 i
private def branches_49_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 4736 then branches_49_74 i else branches_74_99 i
private def branches_0_99 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 3136 then branches_0_49 i else branches_49_99 i

def packedAt (i : ℕ) : PackedRow × ℕ × ℕ := ((branches_0_99 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2.1
def budget (i : ℕ) : ℕ := (packedAt i).2.2
abbrev numRows : ℕ := 88054

end BFAsymptotic.ExactNode.CachedNode18
