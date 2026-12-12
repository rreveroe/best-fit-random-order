import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_152 : block 152 = true := by decide +kernel
private theorem block_153 : block 153 = true := by decide +kernel
private theorem block_154 : block 154 = true := by decide +kernel
private theorem block_155 : block 155 = true := by decide +kernel
private theorem block_156 : block 156 = true := by decide +kernel
private theorem block_157 : block 157 = true := by decide +kernel
private theorem block_158 : block 158 = true := by decide +kernel
private theorem block_159 : block 159 = true := by decide +kernel

theorem checked_S019 (b : ℕ) (hl : 152 ≤ b) (hh : b < 160) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 152 ∨ b = 153 ∨ b = 154 ∨ b = 155 ∨ b = 156 ∨ b = 157 ∨ b = 158 ∨ b = 159 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_152
  · exact block_153
  · exact block_154
  · exact block_155
  · exact block_156
  · exact block_157
  · exact block_158
  · exact block_159

end BFAsymptotic.ExactNode.CachedNode10
