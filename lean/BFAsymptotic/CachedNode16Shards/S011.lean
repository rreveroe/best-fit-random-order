import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_99 : block 99 = true := by decide +kernel
private theorem block_100 : block 100 = true := by decide +kernel
private theorem block_101 : block 101 = true := by decide +kernel
private theorem block_102 : block 102 = true := by decide +kernel
private theorem block_103 : block 103 = true := by decide +kernel
private theorem block_104 : block 104 = true := by decide +kernel
private theorem block_105 : block 105 = true := by decide +kernel
private theorem block_106 : block 106 = true := by decide +kernel
private theorem block_107 : block 107 = true := by decide +kernel

theorem checked_S011 (b : ℕ) (hl : 99 ≤ b) (hh : b < 108) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 99 ∨ b = 100 ∨ b = 101 ∨ b = 102 ∨ b = 103 ∨ b = 104 ∨ b = 105 ∨ b = 106 ∨ b = 107 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_99
  · exact block_100
  · exact block_101
  · exact block_102
  · exact block_103
  · exact block_104
  · exact block_105
  · exact block_106
  · exact block_107

end BFAsymptotic.ExactNode.CachedNode16
