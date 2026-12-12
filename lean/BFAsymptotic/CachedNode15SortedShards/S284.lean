import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1988 : block 1988 = true := by decide +kernel
private theorem block_1989 : block 1989 = true := by decide +kernel
private theorem block_1990 : block 1990 = true := by decide +kernel
private theorem block_1991 : block 1991 = true := by decide +kernel
private theorem block_1992 : block 1992 = true := by decide +kernel
private theorem block_1993 : block 1993 = true := by decide +kernel
private theorem block_1994 : block 1994 = true := by decide +kernel

theorem checked_S284 (b : ℕ) (hl : 1988 ≤ b) (hh : b < 1995) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1988 ∨ b = 1989 ∨ b = 1990 ∨ b = 1991 ∨ b = 1992 ∨ b = 1993 ∨ b = 1994 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1988
  · exact block_1989
  · exact block_1990
  · exact block_1991
  · exact block_1992
  · exact block_1993
  · exact block_1994

end BFAsymptotic.ExactNode.CachedNode15Sorted
