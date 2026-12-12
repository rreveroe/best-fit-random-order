import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3171 : block 3171 = true := by decide +kernel
private theorem block_3172 : block 3172 = true := by decide +kernel
private theorem block_3173 : block 3173 = true := by decide +kernel
private theorem block_3174 : block 3174 = true := by decide +kernel
private theorem block_3175 : block 3175 = true := by decide +kernel
private theorem block_3176 : block 3176 = true := by decide +kernel
private theorem block_3177 : block 3177 = true := by decide +kernel

theorem checked_S453 (b : ℕ) (hl : 3171 ≤ b) (hh : b < 3178) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3171 ∨ b = 3172 ∨ b = 3173 ∨ b = 3174 ∨ b = 3175 ∨ b = 3176 ∨ b = 3177 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3171
  · exact block_3172
  · exact block_3173
  · exact block_3174
  · exact block_3175
  · exact block_3176
  · exact block_3177

end BFAsymptotic.ExactNode.CachedNode15Sorted
