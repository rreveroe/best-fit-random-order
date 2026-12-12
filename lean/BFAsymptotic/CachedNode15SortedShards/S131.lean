import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_917 : block 917 = true := by decide +kernel
private theorem block_918 : block 918 = true := by decide +kernel
private theorem block_919 : block 919 = true := by decide +kernel
private theorem block_920 : block 920 = true := by decide +kernel
private theorem block_921 : block 921 = true := by decide +kernel
private theorem block_922 : block 922 = true := by decide +kernel
private theorem block_923 : block 923 = true := by decide +kernel

theorem checked_S131 (b : ℕ) (hl : 917 ≤ b) (hh : b < 924) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 917 ∨ b = 918 ∨ b = 919 ∨ b = 920 ∨ b = 921 ∨ b = 922 ∨ b = 923 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_917
  · exact block_918
  · exact block_919
  · exact block_920
  · exact block_921
  · exact block_922
  · exact block_923

end BFAsymptotic.ExactNode.CachedNode15Sorted
