import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_120 : block 120 = true := by decide +kernel
private theorem block_121 : block 121 = true := by decide +kernel
private theorem block_122 : block 122 = true := by decide +kernel
private theorem block_123 : block 123 = true := by decide +kernel
private theorem block_124 : block 124 = true := by decide +kernel
private theorem block_125 : block 125 = true := by decide +kernel
private theorem block_126 : block 126 = true := by decide +kernel
private theorem block_127 : block 127 = true := by decide +kernel
private theorem block_128 : block 128 = true := by decide +kernel
private theorem block_129 : block 129 = true := by decide +kernel

theorem checked_S012 (b : ℕ) (hl : 120 ≤ b) (hh : b < 130) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 120 ∨ b = 121 ∨ b = 122 ∨ b = 123 ∨ b = 124 ∨ b = 125 ∨ b = 126 ∨ b = 127 ∨ b = 128 ∨ b = 129 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_120
  · exact block_121
  · exact block_122
  · exact block_123
  · exact block_124
  · exact block_125
  · exact block_126
  · exact block_127
  · exact block_128
  · exact block_129

end BFAsymptotic.ExactNode.CachedNode12
