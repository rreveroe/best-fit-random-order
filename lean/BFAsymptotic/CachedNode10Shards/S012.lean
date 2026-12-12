import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_96 : block 96 = true := by decide +kernel
private theorem block_97 : block 97 = true := by decide +kernel
private theorem block_98 : block 98 = true := by decide +kernel
private theorem block_99 : block 99 = true := by decide +kernel
private theorem block_100 : block 100 = true := by decide +kernel
private theorem block_101 : block 101 = true := by decide +kernel
private theorem block_102 : block 102 = true := by decide +kernel
private theorem block_103 : block 103 = true := by decide +kernel

theorem checked_S012 (b : ℕ) (hl : 96 ≤ b) (hh : b < 104) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 96 ∨ b = 97 ∨ b = 98 ∨ b = 99 ∨ b = 100 ∨ b = 101 ∨ b = 102 ∨ b = 103 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_96
  · exact block_97
  · exact block_98
  · exact block_99
  · exact block_100
  · exact block_101
  · exact block_102
  · exact block_103

end BFAsymptotic.ExactNode.CachedNode10
