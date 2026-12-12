import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2997 : block 2997 = true := by decide +kernel
private theorem block_2998 : block 2998 = true := by decide +kernel
private theorem block_2999 : block 2999 = true := by decide +kernel
private theorem block_3000 : block 3000 = true := by decide +kernel
private theorem block_3001 : block 3001 = true := by decide +kernel
private theorem block_3002 : block 3002 = true := by decide +kernel
private theorem block_3003 : block 3003 = true := by decide +kernel
private theorem block_3004 : block 3004 = true := by decide +kernel
private theorem block_3005 : block 3005 = true := by decide +kernel

theorem checked_S333 (b : ℕ) (hl : 2997 ≤ b) (hh : b < 3006) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2997 ∨ b = 2998 ∨ b = 2999 ∨ b = 3000 ∨ b = 3001 ∨ b = 3002 ∨ b = 3003 ∨ b = 3004 ∨ b = 3005 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2997
  · exact block_2998
  · exact block_2999
  · exact block_3000
  · exact block_3001
  · exact block_3002
  · exact block_3003
  · exact block_3004
  · exact block_3005

end BFAsymptotic.ExactNode.CachedNode16
