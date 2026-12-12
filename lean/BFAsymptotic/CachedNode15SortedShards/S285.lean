import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1995 : block 1995 = true := by decide +kernel
private theorem block_1996 : block 1996 = true := by decide +kernel
private theorem block_1997 : block 1997 = true := by decide +kernel
private theorem block_1998 : block 1998 = true := by decide +kernel
private theorem block_1999 : block 1999 = true := by decide +kernel
private theorem block_2000 : block 2000 = true := by decide +kernel
private theorem block_2001 : block 2001 = true := by decide +kernel

theorem checked_S285 (b : ℕ) (hl : 1995 ≤ b) (hh : b < 2002) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1995 ∨ b = 1996 ∨ b = 1997 ∨ b = 1998 ∨ b = 1999 ∨ b = 2000 ∨ b = 2001 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1995
  · exact block_1996
  · exact block_1997
  · exact block_1998
  · exact block_1999
  · exact block_2000
  · exact block_2001

end BFAsymptotic.ExactNode.CachedNode15Sorted
