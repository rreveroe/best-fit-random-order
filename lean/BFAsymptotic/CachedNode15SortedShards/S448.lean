import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3136 : block 3136 = true := by decide +kernel
private theorem block_3137 : block 3137 = true := by decide +kernel
private theorem block_3138 : block 3138 = true := by decide +kernel
private theorem block_3139 : block 3139 = true := by decide +kernel
private theorem block_3140 : block 3140 = true := by decide +kernel
private theorem block_3141 : block 3141 = true := by decide +kernel
private theorem block_3142 : block 3142 = true := by decide +kernel

theorem checked_S448 (b : ℕ) (hl : 3136 ≤ b) (hh : b < 3143) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3136 ∨ b = 3137 ∨ b = 3138 ∨ b = 3139 ∨ b = 3140 ∨ b = 3141 ∨ b = 3142 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3136
  · exact block_3137
  · exact block_3138
  · exact block_3139
  · exact block_3140
  · exact block_3141
  · exact block_3142

end BFAsymptotic.ExactNode.CachedNode15Sorted
