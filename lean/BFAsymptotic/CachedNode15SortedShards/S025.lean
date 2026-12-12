import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_175 : block 175 = true := by decide +kernel
private theorem block_176 : block 176 = true := by decide +kernel
private theorem block_177 : block 177 = true := by decide +kernel
private theorem block_178 : block 178 = true := by decide +kernel
private theorem block_179 : block 179 = true := by decide +kernel
private theorem block_180 : block 180 = true := by decide +kernel
private theorem block_181 : block 181 = true := by decide +kernel

theorem checked_S025 (b : ℕ) (hl : 175 ≤ b) (hh : b < 182) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 175 ∨ b = 176 ∨ b = 177 ∨ b = 178 ∨ b = 179 ∨ b = 180 ∨ b = 181 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_175
  · exact block_176
  · exact block_177
  · exact block_178
  · exact block_179
  · exact block_180
  · exact block_181

end BFAsymptotic.ExactNode.CachedNode15Sorted
