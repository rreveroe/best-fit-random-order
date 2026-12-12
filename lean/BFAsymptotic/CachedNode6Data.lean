import BFAsymptotic.CachedNode6Data.C000
import BFAsymptotic.CachedNode6Data.C001
import BFAsymptotic.CachedNode6Data.C002
import BFAsymptotic.CachedNode6Data.C003
import BFAsymptotic.CachedNode6Data.C004
import BFAsymptotic.CachedNode6Data.C005
import BFAsymptotic.CachedNode6Data.C006
import BFAsymptotic.CachedNode6Data.C007
import BFAsymptotic.CachedNode6Data.C008
import BFAsymptotic.CachedNode6Data.C009
import BFAsymptotic.CachedNode6Data.C010
import BFAsymptotic.CachedNode6Data.C011
import BFAsymptotic.CachedNode6Data.C012
import BFAsymptotic.CachedNode6Data.C013
import BFAsymptotic.CachedNode6Data.C014
import BFAsymptotic.CachedNode6Data.C015
import BFAsymptotic.CachedNode6Data.C016

namespace BFAsymptotic.ExactNode.CachedNode6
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

def packedAt (i : ℕ) : PackedRow × ℕ := ((branches_0_17 (i/14))[i%14]?).getD default
def row (i : ℕ) : PackedRow := (packedAt i).1
def hint (i : ℕ) : ℕ := (packedAt i).2
abbrev numRows : ℕ := 3684

end BFAsymptotic.ExactNode.CachedNode6
