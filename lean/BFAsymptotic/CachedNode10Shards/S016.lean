import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_128 : block 128 = true := by decide +kernel
private theorem block_129 : block 129 = true := by decide +kernel
private theorem block_130 : block 130 = true := by decide +kernel
private theorem block_131 : block 131 = true := by decide +kernel
private theorem block_132 : block 132 = true := by decide +kernel
private theorem block_133 : block 133 = true := by decide +kernel
private theorem block_134 : block 134 = true := by decide +kernel
private theorem block_135 : block 135 = true := by decide +kernel

theorem checked_S016 (b : ℕ) (hl : 128 ≤ b) (hh : b < 136) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 128 ∨ b = 129 ∨ b = 130 ∨ b = 131 ∨ b = 132 ∨ b = 133 ∨ b = 134 ∨ b = 135 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_128
  · exact block_129
  · exact block_130
  · exact block_131
  · exact block_132
  · exact block_133
  · exact block_134
  · exact block_135

end BFAsymptotic.ExactNode.CachedNode10
