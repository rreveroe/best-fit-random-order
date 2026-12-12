import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3199 : block 3199 = true := by decide +kernel
private theorem block_3200 : block 3200 = true := by decide +kernel
private theorem block_3201 : block 3201 = true := by decide +kernel
private theorem block_3202 : block 3202 = true := by decide +kernel
private theorem block_3203 : block 3203 = true := by decide +kernel
private theorem block_3204 : block 3204 = true := by decide +kernel
private theorem block_3205 : block 3205 = true := by decide +kernel

theorem checked_S457 (b : ℕ) (hl : 3199 ≤ b) (hh : b < 3206) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3199 ∨ b = 3200 ∨ b = 3201 ∨ b = 3202 ∨ b = 3203 ∨ b = 3204 ∨ b = 3205 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3199
  · exact block_3200
  · exact block_3201
  · exact block_3202
  · exact block_3203
  · exact block_3204
  · exact block_3205

end BFAsymptotic.ExactNode.CachedNode15Sorted
