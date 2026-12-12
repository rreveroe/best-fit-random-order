import BFAsymptotic.CachedNode10Data.C000
import BFAsymptotic.CachedNode10Data.C001
import BFAsymptotic.CachedNode10Data.C002
import BFAsymptotic.CachedNode10Data.C003
import BFAsymptotic.CachedNode10Data.C004
import BFAsymptotic.CachedNode10Data.C005
import BFAsymptotic.CachedNode10Data.C006
import BFAsymptotic.CachedNode10Data.C007
import BFAsymptotic.CachedNode10Data.C008
import BFAsymptotic.CachedNode10Data.C009
import BFAsymptotic.CachedNode10Data.C010
import BFAsymptotic.CachedNode10Data.C011
import BFAsymptotic.CachedNode10Data.C012
import BFAsymptotic.CachedNode10Data.C013
import BFAsymptotic.CachedNode10Data.C014
import BFAsymptotic.CachedNode10Data.C015
import BFAsymptotic.CachedNode10Data.C016
import BFAsymptotic.CachedNode10Data.C017
import BFAsymptotic.CachedNode10Data.C018
import BFAsymptotic.CachedNode10Data.C019
import BFAsymptotic.CachedNode10Data.C020
import BFAsymptotic.CachedNode10Data.C021
import BFAsymptotic.CachedNode10Data.C022
import BFAsymptotic.CachedNode10Data.C023
import BFAsymptotic.CachedNode10Data.C024
import BFAsymptotic.CachedNode10Data.C025
import BFAsymptotic.CachedNode10Data.C026
import BFAsymptotic.CachedNode10Data.C027
import BFAsymptotic.CachedNode10Data.C028
import BFAsymptotic.CachedNode10Data.C029
import BFAsymptotic.CachedNode10Data.C030
import BFAsymptotic.CachedNode10Data.C031
import BFAsymptotic.CachedNode10Data.C032
import BFAsymptotic.CachedNode10Data.C033
import BFAsymptotic.CachedNode10Data.C034
import BFAsymptotic.CachedNode10Data.C035
import BFAsymptotic.CachedNode10Data.C036
import BFAsymptotic.CachedNode10Data.C037
import BFAsymptotic.CachedNode10Data.C038
import BFAsymptotic.CachedNode10Data.C039
import BFAsymptotic.CachedNode10Data.C040
import BFAsymptotic.CachedNode10Data.C041
import BFAsymptotic.CachedNode10Data.C042
import BFAsymptotic.CachedNode10Data.C043
import BFAsymptotic.CachedNode10Data.C044
import BFAsymptotic.CachedNode10Data.C045
import BFAsymptotic.CachedNode10Data.C046
import BFAsymptotic.CachedNode10Data.C047
import BFAsymptotic.CachedNode10Data.C048
import BFAsymptotic.CachedNode10Data.C049
import BFAsymptotic.CachedNode10Data.C050
import BFAsymptotic.CachedNode10Data.C051
import BFAsymptotic.CachedNode10Data.C052
import BFAsymptotic.CachedNode10Data.C053
import BFAsymptotic.CachedNode10Data.C054
import BFAsymptotic.CachedNode10Data.C055
import BFAsymptotic.CachedNode10Data.C056
import BFAsymptotic.CachedNode10Data.C057
import BFAsymptotic.CachedNode10Data.C058
import BFAsymptotic.CachedNode10Data.C059
import BFAsymptotic.CachedNode10Data.C060
import BFAsymptotic.CachedNode10Data.C061
import BFAsymptotic.CachedNode10Data.C062
import BFAsymptotic.CachedNode10Data.C063
import BFAsymptotic.CachedNode10Data.C064
import BFAsymptotic.CachedNode10Data.C065
import BFAsymptotic.CachedNode10Data.C066
import BFAsymptotic.CachedNode10Data.C067
import BFAsymptotic.CachedNode10Data.C068
import BFAsymptotic.CachedNode10Data.C069

namespace BFAsymptotic.ExactNode.CachedNode10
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
private def select_C052 (i : ℕ) : Array (PackedRow × ℕ) := page_C052 (i%16)
private def select_C053 (i : ℕ) : Array (PackedRow × ℕ) := page_C053 (i%16)
private def select_C054 (i : ℕ) : Array (PackedRow × ℕ) := page_C054 (i%16)
private def select_C055 (i : ℕ) : Array (PackedRow × ℕ) := page_C055 (i%16)
private def select_C056 (i : ℕ) : Array (PackedRow × ℕ) := page_C056 (i%16)
private def select_C057 (i : ℕ) : Array (PackedRow × ℕ) := page_C057 (i%16)
private def select_C058 (i : ℕ) : Array (PackedRow × ℕ) := page_C058 (i%16)
private def select_C059 (i : ℕ) : Array (PackedRow × ℕ) := page_C059 (i%16)
private def select_C060 (i : ℕ) : Array (PackedRow × ℕ) := page_C060 (i%16)
private def select_C061 (i : ℕ) : Array (PackedRow × ℕ) := page_C061 (i%16)
private def select_C062 (i : ℕ) : Array (PackedRow × ℕ) := page_C062 (i%16)
private def select_C063 (i : ℕ) : Array (PackedRow × ℕ) := page_C063 (i%16)
private def select_C064 (i : ℕ) : Array (PackedRow × ℕ) := page_C064 (i%16)
private def select_C065 (i : ℕ) : Array (PackedRow × ℕ) := page_C065 (i%16)
private def select_C066 (i : ℕ) : Array (PackedRow × ℕ) := page_C066 (i%16)
private def select_C067 (i : ℕ) : Array (PackedRow × ℕ) := page_C067 (i%16)
private def select_C068 (i : ℕ) : Array (PackedRow × ℕ) := page_C068 (i%16)
private def select_C069 (i : ℕ) : Array (PackedRow × ℕ) := page_C069 (i%16)
private def branches_0_2 (i : ℕ) : Array (PackedRow × ℕ) := if i < 16 then select_C000 i else select_C001 i
private def branches_2_4 (i : ℕ) : Array (PackedRow × ℕ) := if i < 48 then select_C002 i else select_C003 i
private def branches_0_4 (i : ℕ) : Array (PackedRow × ℕ) := if i < 32 then branches_0_2 i else branches_2_4 i
private def branches_4_6 (i : ℕ) : Array (PackedRow × ℕ) := if i < 80 then select_C004 i else select_C005 i
private def branches_6_8 (i : ℕ) : Array (PackedRow × ℕ) := if i < 112 then select_C006 i else select_C007 i
private def branches_4_8 (i : ℕ) : Array (PackedRow × ℕ) := if i < 96 then branches_4_6 i else branches_6_8 i
private def branches_0_8 (i : ℕ) : Array (PackedRow × ℕ) := if i < 64 then branches_0_4 i else branches_4_8 i
private def branches_8_10 (i : ℕ) : Array (PackedRow × ℕ) := if i < 144 then select_C008 i else select_C009 i
private def branches_10_12 (i : ℕ) : Array (PackedRow × ℕ) := if i < 176 then select_C010 i else select_C011 i
private def branches_8_12 (i : ℕ) : Array (PackedRow × ℕ) := if i < 160 then branches_8_10 i else branches_10_12 i
private def branches_12_14 (i : ℕ) : Array (PackedRow × ℕ) := if i < 208 then select_C012 i else select_C013 i
private def branches_15_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 256 then select_C015 i else select_C016 i
private def branches_14_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 240 then select_C014 i else branches_15_17 i
private def branches_12_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 224 then branches_12_14 i else branches_14_17 i
private def branches_8_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 192 then branches_8_12 i else branches_12_17 i
private def branches_0_17 (i : ℕ) : Array (PackedRow × ℕ) := if i < 128 then branches_0_8 i else branches_8_17 i
private def branches_17_19 (i : ℕ) : Array (PackedRow × ℕ) := if i < 288 then select_C017 i else select_C018 i
private def branches_19_21 (i : ℕ) : Array (PackedRow × ℕ) := if i < 320 then select_C019 i else select_C020 i
private def branches_17_21 (i : ℕ) : Array (PackedRow × ℕ) := if i < 304 then branches_17_19 i else branches_19_21 i
private def branches_21_23 (i : ℕ) : Array (PackedRow × ℕ) := if i < 352 then select_C021 i else select_C022 i
private def branches_24_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 400 then select_C024 i else select_C025 i
private def branches_23_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 384 then select_C023 i else branches_24_26 i
private def branches_21_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 368 then branches_21_23 i else branches_23_26 i
private def branches_17_26 (i : ℕ) : Array (PackedRow × ℕ) := if i < 336 then branches_17_21 i else branches_21_26 i
private def branches_26_28 (i : ℕ) : Array (PackedRow × ℕ) := if i < 432 then select_C026 i else select_C027 i
private def branches_28_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 464 then select_C028 i else select_C029 i
private def branches_26_30 (i : ℕ) : Array (PackedRow × ℕ) := if i < 448 then branches_26_28 i else branches_28_30 i
private def branches_30_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 496 then select_C030 i else select_C031 i
private def branches_33_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 544 then select_C033 i else select_C034 i
private def branches_32_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 528 then select_C032 i else branches_33_35 i
private def branches_30_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 512 then branches_30_32 i else branches_32_35 i
private def branches_26_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 480 then branches_26_30 i else branches_30_35 i
private def branches_17_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 416 then branches_17_26 i else branches_26_35 i
private def branches_0_35 (i : ℕ) : Array (PackedRow × ℕ) := if i < 272 then branches_0_17 i else branches_17_35 i
private def branches_35_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 576 then select_C035 i else select_C036 i
private def branches_37_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 608 then select_C037 i else select_C038 i
private def branches_35_39 (i : ℕ) : Array (PackedRow × ℕ) := if i < 592 then branches_35_37 i else branches_37_39 i
private def branches_39_41 (i : ℕ) : Array (PackedRow × ℕ) := if i < 640 then select_C039 i else select_C040 i
private def branches_41_43 (i : ℕ) : Array (PackedRow × ℕ) := if i < 672 then select_C041 i else select_C042 i
private def branches_39_43 (i : ℕ) : Array (PackedRow × ℕ) := if i < 656 then branches_39_41 i else branches_41_43 i
private def branches_35_43 (i : ℕ) : Array (PackedRow × ℕ) := if i < 624 then branches_35_39 i else branches_39_43 i
private def branches_43_45 (i : ℕ) : Array (PackedRow × ℕ) := if i < 704 then select_C043 i else select_C044 i
private def branches_45_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 736 then select_C045 i else select_C046 i
private def branches_43_47 (i : ℕ) : Array (PackedRow × ℕ) := if i < 720 then branches_43_45 i else branches_45_47 i
private def branches_47_49 (i : ℕ) : Array (PackedRow × ℕ) := if i < 768 then select_C047 i else select_C048 i
private def branches_50_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 816 then select_C050 i else select_C051 i
private def branches_49_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 800 then select_C049 i else branches_50_52 i
private def branches_47_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 784 then branches_47_49 i else branches_49_52 i
private def branches_43_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 752 then branches_43_47 i else branches_47_52 i
private def branches_35_52 (i : ℕ) : Array (PackedRow × ℕ) := if i < 688 then branches_35_43 i else branches_43_52 i
private def branches_52_54 (i : ℕ) : Array (PackedRow × ℕ) := if i < 848 then select_C052 i else select_C053 i
private def branches_54_56 (i : ℕ) : Array (PackedRow × ℕ) := if i < 880 then select_C054 i else select_C055 i
private def branches_52_56 (i : ℕ) : Array (PackedRow × ℕ) := if i < 864 then branches_52_54 i else branches_54_56 i
private def branches_56_58 (i : ℕ) : Array (PackedRow × ℕ) := if i < 912 then select_C056 i else select_C057 i
private def branches_59_61 (i : ℕ) : Array (PackedRow × ℕ) := if i < 960 then select_C059 i else select_C060 i
private def branches_58_61 (i : ℕ) : Array (PackedRow × ℕ) := if i < 944 then select_C058 i else branches_59_61 i
private def branches_56_61 (i : ℕ) : Array (PackedRow × ℕ) := if i < 928 then branches_56_58 i else branches_58_61 i
private def branches_52_61 (i : ℕ) : Array (PackedRow × ℕ) := if i < 896 then branches_52_56 i else branches_56_61 i
private def branches_61_63 (i : ℕ) : Array (PackedRow × ℕ) := if i < 992 then select_C061 i else select_C062 i
private def branches_63_65 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1024 then select_C063 i else select_C064 i
private def branches_61_65 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1008 then branches_61_63 i else branches_63_65 i
private def branches_65_67 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1056 then select_C065 i else select_C066 i
private def branches_68_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1104 then select_C068 i else select_C069 i
private def branches_67_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1088 then select_C067 i else branches_68_70 i
private def branches_65_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1072 then branches_65_67 i else branches_67_70 i
private def branches_61_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 1040 then branches_61_65 i else branches_65_70 i
private def branches_52_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 976 then branches_52_61 i else branches_61_70 i
private def branches_35_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 832 then branches_35_52 i else branches_52_70 i
private def branches_0_70 (i : ℕ) : Array (PackedRow × ℕ) := if i < 560 then branches_0_35 i else branches_35_70 i

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_70 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 15674

end BFAsymptotic.ExactNode.CachedNode10
