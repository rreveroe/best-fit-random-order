import BFAsymptotic.CachedNode8Data.C000
import BFAsymptotic.CachedNode8Data.C001
import BFAsymptotic.CachedNode8Data.C002
import BFAsymptotic.CachedNode8Data.C003
import BFAsymptotic.CachedNode8Data.C004
import BFAsymptotic.CachedNode8Data.C005
import BFAsymptotic.CachedNode8Data.C006
import BFAsymptotic.CachedNode8Data.C007
import BFAsymptotic.CachedNode8Data.C008
import BFAsymptotic.CachedNode8Data.C009
import BFAsymptotic.CachedNode8Data.C010
import BFAsymptotic.CachedNode8Data.C011
import BFAsymptotic.CachedNode8Data.C012
import BFAsymptotic.CachedNode8Data.C013
import BFAsymptotic.CachedNode8Data.C014
import BFAsymptotic.CachedNode8Data.C015
import BFAsymptotic.CachedNode8Data.C016
import BFAsymptotic.CachedNode8Data.C017
import BFAsymptotic.CachedNode8Data.C018
import BFAsymptotic.CachedNode8Data.C019
import BFAsymptotic.CachedNode8Data.C020
import BFAsymptotic.CachedNode8Data.C021
import BFAsymptotic.CachedNode8Data.C022
import BFAsymptotic.CachedNode8Data.C023
import BFAsymptotic.CachedNode8Data.C024
import BFAsymptotic.CachedNode8Data.C025
import BFAsymptotic.CachedNode8Data.C026
import BFAsymptotic.CachedNode8Data.C027
import BFAsymptotic.CachedNode8Data.C028
import BFAsymptotic.CachedNode8Data.C029
import BFAsymptotic.CachedNode8Data.C030
import BFAsymptotic.CachedNode8Data.C031
import BFAsymptotic.CachedNode8Data.C032
import BFAsymptotic.CachedNode8Data.C033
import BFAsymptotic.CachedNode8Data.C034
import BFAsymptotic.CachedNode8Data.C035
import BFAsymptotic.CachedNode8Data.C036

namespace BFAsymptotic.ExactNode.CachedNode8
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
private def branches_0_2 (i : ℕ) : Array (PackedRow × ℕ) := if i < 16 then select_C000 i else select_C001 i
private def branches_2_4 (i : ℕ) : Array (PackedRow × ℕ) := if i < 48 then select_C002 i else select_C003 i
private def branches_0_4 (i : ℕ) : Array (PackedRow × ℕ) := if i < 32 then branches_0_2 i else branches_2_4 i
private def branches_4_6 (i : ℕ) : Array (PackedRow × ℕ) := if i < 80 then select_C004 i else select_C005 i
private def branches_7_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 128 then select_C007 i else select_C008 i
private def branches_6_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 112 then select_C006 i else branches_7_9 i
private def branches_4_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 96 then branches_4_6 i else branches_6_9 i
private def branches_0_9 (i : ℕ) : Array (PackedRow × ℕ) := if i < 64 then branches_0_4 i else branches_4_9 i
private def branches_9_11 (i : ℕ) : Array (PackedRow × ℕ) := if i < 160 then select_C009 i else select_C010 i
private def branches_11_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 192 then select_C011 i else select_C012 i
private def branches_9_13 (i : ℕ) : Array (PackedRow × ℕ) := if i < 176 then branches_9_11 i else branches_11_13 i
private def branches_13_15 (i : ℕ) : Array (PackedRow × ℕ) := if i < 224 then select_C013 i else select_C014 i
private def branches_16_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 272 then select_C016 i else select_C017 i
private def branches_15_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 256 then select_C015 i else branches_16_18 i
private def branches_13_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 240 then branches_13_15 i else branches_15_18 i
private def branches_9_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 208 then branches_9_13 i else branches_13_18 i
private def branches_0_18 (i : ℕ) : Array (PackedRow × ℕ) := if i < 144 then branches_0_9 i else branches_9_18 i
private def branches_18_20 (i : ℕ) : Array (PackedRow × ℕ) := if i < 304 then select_C018 i else select_C019 i
private def branches_20_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 336 then select_C020 i else select_C021 i
private def branches_18_22 (i : ℕ) : Array (PackedRow × ℕ) := if i < 320 then branches_18_20 i else branches_20_22 i
private def branches_22_24 (i : ℕ) : Array (PackedRow × ℕ) := if i < 368 then select_C022 i else select_C023 i
private def branches_25_27 (i : ℕ) : Array (PackedRow × ℕ) := if i < 416 then select_C025 i else select_C026 i
private def branches_24_27 (i : ℕ) : Array (PackedRow × ℕ) := if i < 400 then select_C024 i else branches_25_27 i
private def branches_22_27 (i : ℕ) : Array (PackedRow × ℕ) := if i < 384 then branches_22_24 i else branches_24_27 i
private def branches_18_27 (i : ℕ) : Array (PackedRow × ℕ) := if i < 352 then branches_18_22 i else branches_22_27 i
private def branches_27_29 (i : ℕ) : Array (PackedRow × ℕ) := if i < 448 then select_C027 i else select_C028 i
private def branches_30_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 496 then select_C030 i else select_C031 i
private def branches_29_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 480 then select_C029 i else branches_30_32 i
private def branches_27_32 (i : ℕ) : Array (PackedRow × ℕ) := if i < 464 then branches_27_29 i else branches_29_32 i
private def branches_32_34 (i : ℕ) : Array (PackedRow × ℕ) := if i < 528 then select_C032 i else select_C033 i
private def branches_35_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 576 then select_C035 i else select_C036 i
private def branches_34_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 560 then select_C034 i else branches_35_37 i
private def branches_32_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 544 then branches_32_34 i else branches_34_37 i
private def branches_27_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 512 then branches_27_32 i else branches_32_37 i
private def branches_18_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 432 then branches_18_27 i else branches_27_37 i
private def branches_0_37 (i : ℕ) : Array (PackedRow × ℕ) := if i < 288 then branches_0_18 i else branches_18_37 i

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_37 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 8249

end BFAsymptotic.ExactNode.CachedNode8
