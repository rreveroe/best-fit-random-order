import BFAsymptotic.CachedNode13Data.C000
import BFAsymptotic.CachedNode13Data.C001
import BFAsymptotic.CachedNode13Data.C002
import BFAsymptotic.CachedNode13Data.C003
import BFAsymptotic.CachedNode13Data.C004
import BFAsymptotic.CachedNode13Data.C005
import BFAsymptotic.CachedNode13Data.C006
import BFAsymptotic.CachedNode13Data.C007
import BFAsymptotic.CachedNode13Data.C008
import BFAsymptotic.CachedNode13Data.C009
import BFAsymptotic.CachedNode13Data.C010
import BFAsymptotic.CachedNode13Data.C011
import BFAsymptotic.CachedNode13Data.C012
import BFAsymptotic.CachedNode13Data.C013
import BFAsymptotic.CachedNode13Data.C014
import BFAsymptotic.CachedNode13Data.C015
import BFAsymptotic.CachedNode13Data.C016
import BFAsymptotic.CachedNode13Data.C017
import BFAsymptotic.CachedNode13Data.C018
import BFAsymptotic.CachedNode13Data.C019
import BFAsymptotic.CachedNode13Data.C020
import BFAsymptotic.CachedNode13Data.C021
import BFAsymptotic.CachedNode13Data.C022
import BFAsymptotic.CachedNode13Data.C023
import BFAsymptotic.CachedNode13Data.C024
import BFAsymptotic.CachedNode13Data.C025
import BFAsymptotic.CachedNode13Data.C026
import BFAsymptotic.CachedNode13Data.C027
import BFAsymptotic.CachedNode13Data.C028
import BFAsymptotic.CachedNode13Data.C029
import BFAsymptotic.CachedNode13Data.C030
import BFAsymptotic.CachedNode13Data.C031
import BFAsymptotic.CachedNode13Data.C032
import BFAsymptotic.CachedNode13Data.C033
import BFAsymptotic.CachedNode13Data.C034
import BFAsymptotic.CachedNode13Data.C035
import BFAsymptotic.CachedNode13Data.C036
import BFAsymptotic.CachedNode13Data.C037
import BFAsymptotic.CachedNode13Data.C038
import BFAsymptotic.CachedNode13Data.C039
import BFAsymptotic.CachedNode13Data.C040
import BFAsymptotic.CachedNode13Data.C041
import BFAsymptotic.CachedNode13Data.C042
import BFAsymptotic.CachedNode13Data.C043
import BFAsymptotic.CachedNode13Data.C044
import BFAsymptotic.CachedNode13Data.C045
import BFAsymptotic.CachedNode13Data.C046
import BFAsymptotic.CachedNode13Data.C047
import BFAsymptotic.CachedNode13Data.C048
import BFAsymptotic.CachedNode13Data.C049
import BFAsymptotic.CachedNode13Data.C050
import BFAsymptotic.CachedNode13Data.C051
import BFAsymptotic.CachedNode13Data.C052
import BFAsymptotic.CachedNode13Data.C053
import BFAsymptotic.CachedNode13Data.C054
import BFAsymptotic.CachedNode13Data.C055
import BFAsymptotic.CachedNode13Data.C056
import BFAsymptotic.CachedNode13Data.C057
import BFAsymptotic.CachedNode13Data.C058
import BFAsymptotic.CachedNode13Data.C059
import BFAsymptotic.CachedNode13Data.C060
import BFAsymptotic.CachedNode13Data.C061
import BFAsymptotic.CachedNode13Data.C062
import BFAsymptotic.CachedNode13Data.C063
import BFAsymptotic.CachedNode13Data.C064
import BFAsymptotic.CachedNode13Data.C065
import BFAsymptotic.CachedNode13Data.C066
import BFAsymptotic.CachedNode13Data.C067
import BFAsymptotic.CachedNode13Data.C068
import BFAsymptotic.CachedNode13Data.C069
import BFAsymptotic.CachedNode13Data.C070
import BFAsymptotic.CachedNode13Data.C071
import BFAsymptotic.CachedNode13Data.C072
import BFAsymptotic.CachedNode13Data.C073
import BFAsymptotic.CachedNode13Data.C074
import BFAsymptotic.CachedNode13Data.C075

namespace BFAsymptotic.ExactNode.CachedNode13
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
private def branches_0_2 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 32 then select_C000 i else select_C001 i
private def branches_2_4 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 96 then select_C002 i else select_C003 i
private def branches_0_4 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 64 then branches_0_2 i else branches_2_4 i
private def branches_4_6 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 160 then select_C004 i else select_C005 i
private def branches_7_9 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 256 then select_C007 i else select_C008 i
private def branches_6_9 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 224 then select_C006 i else branches_7_9 i
private def branches_4_9 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 192 then branches_4_6 i else branches_6_9 i
private def branches_0_9 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 128 then branches_0_4 i else branches_4_9 i
private def branches_9_11 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 320 then select_C009 i else select_C010 i
private def branches_12_14 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 416 then select_C012 i else select_C013 i
private def branches_11_14 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 384 then select_C011 i else branches_12_14 i
private def branches_9_14 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 352 then branches_9_11 i else branches_11_14 i
private def branches_14_16 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 480 then select_C014 i else select_C015 i
private def branches_17_19 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 576 then select_C017 i else select_C018 i
private def branches_16_19 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 544 then select_C016 i else branches_17_19 i
private def branches_14_19 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 512 then branches_14_16 i else branches_16_19 i
private def branches_9_19 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 448 then branches_9_14 i else branches_14_19 i
private def branches_0_19 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 288 then branches_0_9 i else branches_9_19 i
private def branches_19_21 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 640 then select_C019 i else select_C020 i
private def branches_21_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 704 then select_C021 i else select_C022 i
private def branches_19_23 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 672 then branches_19_21 i else branches_21_23 i
private def branches_23_25 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 768 then select_C023 i else select_C024 i
private def branches_26_28 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 864 then select_C026 i else select_C027 i
private def branches_25_28 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 832 then select_C025 i else branches_26_28 i
private def branches_23_28 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 800 then branches_23_25 i else branches_25_28 i
private def branches_19_28 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 736 then branches_19_23 i else branches_23_28 i
private def branches_28_30 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 928 then select_C028 i else select_C029 i
private def branches_31_33 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1024 then select_C031 i else select_C032 i
private def branches_30_33 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 992 then select_C030 i else branches_31_33 i
private def branches_28_33 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 960 then branches_28_30 i else branches_30_33 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1088 then select_C033 i else select_C034 i
private def branches_36_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1184 then select_C036 i else select_C037 i
private def branches_35_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1152 then select_C035 i else branches_36_38 i
private def branches_33_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1120 then branches_33_35 i else branches_35_38 i
private def branches_28_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1056 then branches_28_33 i else branches_33_38 i
private def branches_19_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 896 then branches_19_28 i else branches_28_38 i
private def branches_0_38 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 608 then branches_0_19 i else branches_19_38 i
private def branches_38_40 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1248 then select_C038 i else select_C039 i
private def branches_40_42 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1312 then select_C040 i else select_C041 i
private def branches_38_42 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1280 then branches_38_40 i else branches_40_42 i
private def branches_42_44 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1376 then select_C042 i else select_C043 i
private def branches_45_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1472 then select_C045 i else select_C046 i
private def branches_44_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1440 then select_C044 i else branches_45_47 i
private def branches_42_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1408 then branches_42_44 i else branches_44_47 i
private def branches_38_47 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1344 then branches_38_42 i else branches_42_47 i
private def branches_47_49 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1536 then select_C047 i else select_C048 i
private def branches_50_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1632 then select_C050 i else select_C051 i
private def branches_49_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1600 then select_C049 i else branches_50_52 i
private def branches_47_52 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1568 then branches_47_49 i else branches_49_52 i
private def branches_52_54 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1696 then select_C052 i else select_C053 i
private def branches_55_57 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1792 then select_C055 i else select_C056 i
private def branches_54_57 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1760 then select_C054 i else branches_55_57 i
private def branches_52_57 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1728 then branches_52_54 i else branches_54_57 i
private def branches_47_57 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1664 then branches_47_52 i else branches_52_57 i
private def branches_38_57 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1504 then branches_38_47 i else branches_47_57 i
private def branches_57_59 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1856 then select_C057 i else select_C058 i
private def branches_59_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1920 then select_C059 i else select_C060 i
private def branches_57_61 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1888 then branches_57_59 i else branches_59_61 i
private def branches_61_63 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1984 then select_C061 i else select_C062 i
private def branches_64_66 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2080 then select_C064 i else select_C065 i
private def branches_63_66 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2048 then select_C063 i else branches_64_66 i
private def branches_61_66 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2016 then branches_61_63 i else branches_63_66 i
private def branches_57_66 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1952 then branches_57_61 i else branches_61_66 i
private def branches_66_68 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2144 then select_C066 i else select_C067 i
private def branches_69_71 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2240 then select_C069 i else select_C070 i
private def branches_68_71 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2208 then select_C068 i else branches_69_71 i
private def branches_66_71 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2176 then branches_66_68 i else branches_68_71 i
private def branches_71_73 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2304 then select_C071 i else select_C072 i
private def branches_74_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2400 then select_C074 i else select_C075 i
private def branches_73_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2368 then select_C073 i else branches_74_76 i
private def branches_71_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2336 then branches_71_73 i else branches_73_76 i
private def branches_66_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2272 then branches_66_71 i else branches_71_76 i
private def branches_57_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 2112 then branches_57_66 i else branches_66_76 i
private def branches_38_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1824 then branches_38_57 i else branches_57_76 i
private def branches_0_76 (i : ℕ) : Array (PackedRow × ℕ × ℕ) := if i < 1216 then branches_0_38 i else branches_38_76 i

def packedAt (i : ℕ) : PackedRow × ℕ × ℕ := ((branches_0_76 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2.1
def groupCode (i : ℕ) : ℕ := (packedAt i).2.2
abbrev numRows : ℕ := 33714

end BFAsymptotic.ExactNode.CachedNode13
