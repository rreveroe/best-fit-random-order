import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_994 : block 994 = true := by decide +kernel
private theorem block_995 : block 995 = true := by decide +kernel
private theorem block_996 : block 996 = true := by decide +kernel
private theorem block_997 : block 997 = true := by decide +kernel
private theorem block_998 : block 998 = true := by decide +kernel
private theorem block_999 : block 999 = true := by decide +kernel
private theorem block_1000 : block 1000 = true := by decide +kernel

theorem checked_S142 (b : ℕ) (hl : 994 ≤ b) (hh : b < 1001) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 994 ∨ b = 995 ∨ b = 996 ∨ b = 997 ∨ b = 998 ∨ b = 999 ∨ b = 1000 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_994
  · exact block_995
  · exact block_996
  · exact block_997
  · exact block_998
  · exact block_999
  · exact block_1000

end BFAsymptotic.ExactNode.CachedNode15Sorted
