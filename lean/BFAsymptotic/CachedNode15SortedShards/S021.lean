import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_147 : block 147 = true := by decide +kernel
private theorem block_148 : block 148 = true := by decide +kernel
private theorem block_149 : block 149 = true := by decide +kernel
private theorem block_150 : block 150 = true := by decide +kernel
private theorem block_151 : block 151 = true := by decide +kernel
private theorem block_152 : block 152 = true := by decide +kernel
private theorem block_153 : block 153 = true := by decide +kernel

theorem checked_S021 (b : ℕ) (hl : 147 ≤ b) (hh : b < 154) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 147 ∨ b = 148 ∨ b = 149 ∨ b = 150 ∨ b = 151 ∨ b = 152 ∨ b = 153 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_147
  · exact block_148
  · exact block_149
  · exact block_150
  · exact block_151
  · exact block_152
  · exact block_153

end BFAsymptotic.ExactNode.CachedNode15Sorted
