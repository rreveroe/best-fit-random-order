import BFAsymptotic.CachedNode14Data.C000
import BFAsymptotic.CachedNode14Data.C001
import BFAsymptotic.CachedNode14Data.C002
import BFAsymptotic.CachedNode14Data.C003
import BFAsymptotic.CachedNode14Data.C004
import BFAsymptotic.CachedNode14Data.C005
import BFAsymptotic.CachedNode14Data.C006
import BFAsymptotic.CachedNode14Data.C007
import BFAsymptotic.CachedNode14Data.C008
import BFAsymptotic.CachedNode14Data.C009
import BFAsymptotic.CachedNode14Data.C010
import BFAsymptotic.CachedNode14Data.C011
import BFAsymptotic.CachedNode14Data.C012
import BFAsymptotic.CachedNode14Data.C013
import BFAsymptotic.CachedNode14Data.C014
import BFAsymptotic.CachedNode14Data.C015
import BFAsymptotic.CachedNode14Data.C016
import BFAsymptotic.CachedNode14Data.C017
import BFAsymptotic.CachedNode14Data.C018
import BFAsymptotic.CachedNode14Data.C019
import BFAsymptotic.CachedNode14Data.C020
import BFAsymptotic.CachedNode14Data.C021
import BFAsymptotic.CachedNode14Data.C022
import BFAsymptotic.CachedNode14Data.C023
import BFAsymptotic.CachedNode14Data.C024
import BFAsymptotic.CachedNode14Data.C025
import BFAsymptotic.CachedNode14Data.C026
import BFAsymptotic.CachedNode14Data.C027
import BFAsymptotic.CachedNode14Data.C028
import BFAsymptotic.CachedNode14Data.C029
import BFAsymptotic.CachedNode14Data.C030
import BFAsymptotic.CachedNode14Data.C031
import BFAsymptotic.CachedNode14Data.C032
import BFAsymptotic.CachedNode14Data.C033
import BFAsymptotic.CachedNode14Data.C034
import BFAsymptotic.CachedNode14Data.C035
import BFAsymptotic.CachedNode14Data.C036
import BFAsymptotic.CachedNode14Data.C037
import BFAsymptotic.CachedNode14Data.C038
import BFAsymptotic.CachedNode14Data.C039
import BFAsymptotic.CachedNode14Data.C040
import BFAsymptotic.CachedNode14Data.C041
import BFAsymptotic.CachedNode14Data.C042
import BFAsymptotic.CachedNode14Data.C043
import BFAsymptotic.CachedNode14Data.C044
import BFAsymptotic.CachedNode14Data.C045
import BFAsymptotic.CachedNode14Data.C046
import BFAsymptotic.CachedNode14Data.C047
import BFAsymptotic.CachedNode14Data.C048
import BFAsymptotic.CachedNode14Data.C049
import BFAsymptotic.CachedNode14Data.C050
import BFAsymptotic.CachedNode14Data.C051
import BFAsymptotic.CachedNode14Data.C052
import BFAsymptotic.CachedNode14Data.C053
import BFAsymptotic.CachedNode14Data.C054
import BFAsymptotic.CachedNode14Data.C055
import BFAsymptotic.CachedNode14Data.C056
import BFAsymptotic.CachedNode14Data.C057
import BFAsymptotic.CachedNode14Data.C058
import BFAsymptotic.CachedNode14Data.C059
import BFAsymptotic.CachedNode14Data.C060
import BFAsymptotic.CachedNode14Data.C061
import BFAsymptotic.CachedNode14Data.C062
import BFAsymptotic.CachedNode14Data.C063
import BFAsymptotic.CachedNode14Data.C064
import BFAsymptotic.CachedNode14Data.C065
import BFAsymptotic.CachedNode14Data.C066
import BFAsymptotic.CachedNode14Data.C067
import BFAsymptotic.CachedNode14Data.C068
import BFAsymptotic.CachedNode14Data.C069
import BFAsymptotic.CachedNode14Data.C070
import BFAsymptotic.CachedNode14Data.C071
import BFAsymptotic.CachedNode14Data.C072
import BFAsymptotic.CachedNode14Data.C073
import BFAsymptotic.CachedNode14Data.C074
import BFAsymptotic.CachedNode14Data.C075
import BFAsymptotic.CachedNode14Data.C076
import BFAsymptotic.CachedNode14Data.C077
import BFAsymptotic.CachedNode14Data.C078
import BFAsymptotic.CachedNode14Data.C079
import BFAsymptotic.CachedNode14Data.C080
import BFAsymptotic.CachedNode14Data.C081
import BFAsymptotic.CachedNode14Data.C082
import BFAsymptotic.CachedNode14Data.C083
import BFAsymptotic.CachedNode14Data.C084
import BFAsymptotic.CachedNode14Data.C085
import BFAsymptotic.CachedNode14Data.C086
import BFAsymptotic.CachedNode14Data.C087
import BFAsymptotic.CachedNode14Data.C088
import BFAsymptotic.CachedNode14Data.C089
import BFAsymptotic.CachedNode14Data.C090
import BFAsymptotic.CachedNode14Data.C091
import BFAsymptotic.CachedNode14Data.C092
import BFAsymptotic.CachedNode14Data.C093

namespace BFAsymptotic.ExactNode.CachedNode14
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private def select_C000 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C000 (i%32)
private def select_C001 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C001 (i%32)
private def select_C002 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C002 (i%32)
private def select_C003 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C003 (i%32)
private def select_C004 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C004 (i%32)
private def select_C005 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C005 (i%32)
private def select_C006 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C006 (i%32)
private def select_C007 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C007 (i%32)
private def select_C008 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C008 (i%32)
private def select_C009 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C009 (i%32)
private def select_C010 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C010 (i%32)
private def select_C011 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C011 (i%32)
private def select_C012 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C012 (i%32)
private def select_C013 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C013 (i%32)
private def select_C014 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C014 (i%32)
private def select_C015 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C015 (i%32)
private def select_C016 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C016 (i%32)
private def select_C017 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C017 (i%32)
private def select_C018 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C018 (i%32)
private def select_C019 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C019 (i%32)
private def select_C020 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C020 (i%32)
private def select_C021 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C021 (i%32)
private def select_C022 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C022 (i%32)
private def select_C023 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C023 (i%32)
private def select_C024 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C024 (i%32)
private def select_C025 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C025 (i%32)
private def select_C026 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C026 (i%32)
private def select_C027 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C027 (i%32)
private def select_C028 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C028 (i%32)
private def select_C029 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C029 (i%32)
private def select_C030 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C030 (i%32)
private def select_C031 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C031 (i%32)
private def select_C032 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C032 (i%32)
private def select_C033 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C033 (i%32)
private def select_C034 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C034 (i%32)
private def select_C035 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C035 (i%32)
private def select_C036 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C036 (i%32)
private def select_C037 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C037 (i%32)
private def select_C038 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C038 (i%32)
private def select_C039 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C039 (i%32)
private def select_C040 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C040 (i%32)
private def select_C041 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C041 (i%32)
private def select_C042 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C042 (i%32)
private def select_C043 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C043 (i%32)
private def select_C044 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C044 (i%32)
private def select_C045 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C045 (i%32)
private def select_C046 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C046 (i%32)
private def select_C047 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C047 (i%32)
private def select_C048 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C048 (i%32)
private def select_C049 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C049 (i%32)
private def select_C050 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C050 (i%32)
private def select_C051 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C051 (i%32)
private def select_C052 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C052 (i%32)
private def select_C053 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C053 (i%32)
private def select_C054 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C054 (i%32)
private def select_C055 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C055 (i%32)
private def select_C056 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C056 (i%32)
private def select_C057 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C057 (i%32)
private def select_C058 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C058 (i%32)
private def select_C059 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C059 (i%32)
private def select_C060 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C060 (i%32)
private def select_C061 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C061 (i%32)
private def select_C062 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C062 (i%32)
private def select_C063 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C063 (i%32)
private def select_C064 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C064 (i%32)
private def select_C065 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C065 (i%32)
private def select_C066 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C066 (i%32)
private def select_C067 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C067 (i%32)
private def select_C068 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C068 (i%32)
private def select_C069 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C069 (i%32)
private def select_C070 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C070 (i%32)
private def select_C071 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C071 (i%32)
private def select_C072 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C072 (i%32)
private def select_C073 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C073 (i%32)
private def select_C074 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C074 (i%32)
private def select_C075 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C075 (i%32)
private def select_C076 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C076 (i%32)
private def select_C077 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C077 (i%32)
private def select_C078 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C078 (i%32)
private def select_C079 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C079 (i%32)
private def select_C080 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C080 (i%32)
private def select_C081 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C081 (i%32)
private def select_C082 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C082 (i%32)
private def select_C083 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C083 (i%32)
private def select_C084 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C084 (i%32)
private def select_C085 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C085 (i%32)
private def select_C086 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C086 (i%32)
private def select_C087 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C087 (i%32)
private def select_C088 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C088 (i%32)
private def select_C089 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C089 (i%32)
private def select_C090 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C090 (i%32)
private def select_C091 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C091 (i%32)
private def select_C092 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C092 (i%32)
private def select_C093 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := page_C093 (i%32)
private def branches_0_2 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 32 then select_C000 i else select_C001 i
private def branches_3_5 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 128 then select_C003 i else select_C004 i
private def branches_2_5 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 96 then select_C002 i else branches_3_5 i
private def branches_0_5 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 64 then branches_0_2 i else branches_2_5 i
private def branches_6_8 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 224 then select_C006 i else select_C007 i
private def branches_5_8 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 192 then select_C005 i else branches_6_8 i
private def branches_9_11 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 320 then select_C009 i else select_C010 i
private def branches_8_11 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 288 then select_C008 i else branches_9_11 i
private def branches_5_11 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 256 then branches_5_8 i else branches_8_11 i
private def branches_0_11 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 160 then branches_0_5 i else branches_5_11 i
private def branches_12_14 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 416 then select_C012 i else select_C013 i
private def branches_11_14 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 384 then select_C011 i else branches_12_14 i
private def branches_15_17 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 512 then select_C015 i else select_C016 i
private def branches_14_17 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 480 then select_C014 i else branches_15_17 i
private def branches_11_17 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 448 then branches_11_14 i else branches_14_17 i
private def branches_18_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 608 then select_C018 i else select_C019 i
private def branches_17_20 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 576 then select_C017 i else branches_18_20 i
private def branches_21_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 704 then select_C021 i else select_C022 i
private def branches_20_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 672 then select_C020 i else branches_21_23 i
private def branches_17_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 640 then branches_17_20 i else branches_20_23 i
private def branches_11_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 544 then branches_11_17 i else branches_17_23 i
private def branches_0_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 352 then branches_0_11 i else branches_11_23 i
private def branches_24_26 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 800 then select_C024 i else select_C025 i
private def branches_23_26 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 768 then select_C023 i else branches_24_26 i
private def branches_27_29 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 896 then select_C027 i else select_C028 i
private def branches_26_29 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 864 then select_C026 i else branches_27_29 i
private def branches_23_29 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 832 then branches_23_26 i else branches_26_29 i
private def branches_30_32 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 992 then select_C030 i else select_C031 i
private def branches_29_32 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 960 then select_C029 i else branches_30_32 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1088 then select_C033 i else select_C034 i
private def branches_32_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1056 then select_C032 i else branches_33_35 i
private def branches_29_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1024 then branches_29_32 i else branches_32_35 i
private def branches_23_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 928 then branches_23_29 i else branches_29_35 i
private def branches_36_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1184 then select_C036 i else select_C037 i
private def branches_35_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1152 then select_C035 i else branches_36_38 i
private def branches_39_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1280 then select_C039 i else select_C040 i
private def branches_38_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1248 then select_C038 i else branches_39_41 i
private def branches_35_41 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1216 then branches_35_38 i else branches_38_41 i
private def branches_42_44 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1376 then select_C042 i else select_C043 i
private def branches_41_44 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1344 then select_C041 i else branches_42_44 i
private def branches_45_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1472 then select_C045 i else select_C046 i
private def branches_44_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1440 then select_C044 i else branches_45_47 i
private def branches_41_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1408 then branches_41_44 i else branches_44_47 i
private def branches_35_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1312 then branches_35_41 i else branches_41_47 i
private def branches_23_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1120 then branches_23_35 i else branches_35_47 i
private def branches_0_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 736 then branches_0_23 i else branches_23_47 i
private def branches_47_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1536 then select_C047 i else select_C048 i
private def branches_50_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1632 then select_C050 i else select_C051 i
private def branches_49_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1600 then select_C049 i else branches_50_52 i
private def branches_47_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1568 then branches_47_49 i else branches_49_52 i
private def branches_53_55 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1728 then select_C053 i else select_C054 i
private def branches_52_55 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1696 then select_C052 i else branches_53_55 i
private def branches_56_58 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1824 then select_C056 i else select_C057 i
private def branches_55_58 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1792 then select_C055 i else branches_56_58 i
private def branches_52_58 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1760 then branches_52_55 i else branches_55_58 i
private def branches_47_58 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1664 then branches_47_52 i else branches_52_58 i
private def branches_59_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1920 then select_C059 i else select_C060 i
private def branches_58_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1888 then select_C058 i else branches_59_61 i
private def branches_62_64 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2016 then select_C062 i else select_C063 i
private def branches_61_64 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1984 then select_C061 i else branches_62_64 i
private def branches_58_64 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1952 then branches_58_61 i else branches_61_64 i
private def branches_65_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2112 then select_C065 i else select_C066 i
private def branches_64_67 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2080 then select_C064 i else branches_65_67 i
private def branches_68_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2208 then select_C068 i else select_C069 i
private def branches_67_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2176 then select_C067 i else branches_68_70 i
private def branches_64_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2144 then branches_64_67 i else branches_67_70 i
private def branches_58_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2048 then branches_58_64 i else branches_64_70 i
private def branches_47_70 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1856 then branches_47_58 i else branches_58_70 i
private def branches_71_73 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2304 then select_C071 i else select_C072 i
private def branches_70_73 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2272 then select_C070 i else branches_71_73 i
private def branches_74_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2400 then select_C074 i else select_C075 i
private def branches_73_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2368 then select_C073 i else branches_74_76 i
private def branches_70_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2336 then branches_70_73 i else branches_73_76 i
private def branches_77_79 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2496 then select_C077 i else select_C078 i
private def branches_76_79 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2464 then select_C076 i else branches_77_79 i
private def branches_80_82 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2592 then select_C080 i else select_C081 i
private def branches_79_82 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2560 then select_C079 i else branches_80_82 i
private def branches_76_82 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2528 then branches_76_79 i else branches_79_82 i
private def branches_70_82 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2432 then branches_70_76 i else branches_76_82 i
private def branches_83_85 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2688 then select_C083 i else select_C084 i
private def branches_82_85 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2656 then select_C082 i else branches_83_85 i
private def branches_86_88 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2784 then select_C086 i else select_C087 i
private def branches_85_88 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2752 then select_C085 i else branches_86_88 i
private def branches_82_88 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2720 then branches_82_85 i else branches_85_88 i
private def branches_89_91 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2880 then select_C089 i else select_C090 i
private def branches_88_91 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2848 then select_C088 i else branches_89_91 i
private def branches_92_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2976 then select_C092 i else select_C093 i
private def branches_91_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2944 then select_C091 i else branches_92_94 i
private def branches_88_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2912 then branches_88_91 i else branches_91_94 i
private def branches_82_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2816 then branches_82_88 i else branches_88_94 i
private def branches_70_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2624 then branches_70_82 i else branches_82_94 i
private def branches_47_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2240 then branches_47_70 i else branches_70_94 i
private def branches_0_94 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1504 then branches_0_47 i else branches_47_94 i

def packedAt (i : ℕ) : PackedRow × ℕ × ℕ := ((branches_0_94 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2.1
def groupCode (i : ℕ) : ℕ := (packedAt i).2.2
abbrev numRows : ℕ := 41920

end BFAsymptotic.ExactNode.CachedNode14
