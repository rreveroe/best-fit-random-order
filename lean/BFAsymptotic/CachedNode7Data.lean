import BFAsymptotic.CachedNode7Data.C000
import BFAsymptotic.CachedNode7Data.C001
import BFAsymptotic.CachedNode7Data.C002
import BFAsymptotic.CachedNode7Data.C003
import BFAsymptotic.CachedNode7Data.C004
import BFAsymptotic.CachedNode7Data.C005
import BFAsymptotic.CachedNode7Data.C006
import BFAsymptotic.CachedNode7Data.C007
import BFAsymptotic.CachedNode7Data.C008
import BFAsymptotic.CachedNode7Data.C009
import BFAsymptotic.CachedNode7Data.C010
import BFAsymptotic.CachedNode7Data.C011
import BFAsymptotic.CachedNode7Data.C012
import BFAsymptotic.CachedNode7Data.C013
import BFAsymptotic.CachedNode7Data.C014
import BFAsymptotic.CachedNode7Data.C015
import BFAsymptotic.CachedNode7Data.C016
import BFAsymptotic.CachedNode7Data.C017
import BFAsymptotic.CachedNode7Data.C018
import BFAsymptotic.CachedNode7Data.C019
import BFAsymptotic.CachedNode7Data.C020
import BFAsymptotic.CachedNode7Data.C021
import BFAsymptotic.CachedNode7Data.C022
import BFAsymptotic.CachedNode7Data.C023
import BFAsymptotic.CachedNode7Data.C024
import BFAsymptotic.CachedNode7Data.C025

namespace BFAsymptotic.ExactNode.CachedNode7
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

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_26 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 5653

end BFAsymptotic.ExactNode.CachedNode7
