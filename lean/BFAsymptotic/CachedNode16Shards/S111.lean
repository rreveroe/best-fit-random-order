import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_999 : block 999 = true := by decide +kernel
private theorem block_1000 : block 1000 = true := by decide +kernel
private theorem block_1001 : block 1001 = true := by decide +kernel
private theorem block_1002 : block 1002 = true := by decide +kernel
private theorem block_1003 : block 1003 = true := by decide +kernel
private theorem block_1004 : block 1004 = true := by decide +kernel
private theorem block_1005 : block 1005 = true := by decide +kernel
private theorem block_1006 : block 1006 = true := by decide +kernel
private theorem block_1007 : block 1007 = true := by decide +kernel

theorem checked_S111 (b : ℕ) (hl : 999 ≤ b) (hh : b < 1008) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 999 ∨ b = 1000 ∨ b = 1001 ∨ b = 1002 ∨ b = 1003 ∨ b = 1004 ∨ b = 1005 ∨ b = 1006 ∨ b = 1007 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_999
  · exact block_1000
  · exact block_1001
  · exact block_1002
  · exact block_1003
  · exact block_1004
  · exact block_1005
  · exact block_1006
  · exact block_1007

end BFAsymptotic.ExactNode.CachedNode16
