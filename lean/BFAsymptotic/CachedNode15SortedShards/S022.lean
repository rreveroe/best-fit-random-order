import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_154 : block 154 = true := by decide +kernel
private theorem block_155 : block 155 = true := by decide +kernel
private theorem block_156 : block 156 = true := by decide +kernel
private theorem block_157 : block 157 = true := by decide +kernel
private theorem block_158 : block 158 = true := by decide +kernel
private theorem block_159 : block 159 = true := by decide +kernel
private theorem block_160 : block 160 = true := by decide +kernel

theorem checked_S022 (b : ℕ) (hl : 154 ≤ b) (hh : b < 161) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 154 ∨ b = 155 ∨ b = 156 ∨ b = 157 ∨ b = 158 ∨ b = 159 ∨ b = 160 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_154
  · exact block_155
  · exact block_156
  · exact block_157
  · exact block_158
  · exact block_159
  · exact block_160

end BFAsymptotic.ExactNode.CachedNode15Sorted
