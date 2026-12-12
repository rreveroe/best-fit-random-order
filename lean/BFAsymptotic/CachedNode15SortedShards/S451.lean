import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3157 : block 3157 = true := by decide +kernel
private theorem block_3158 : block 3158 = true := by decide +kernel
private theorem block_3159 : block 3159 = true := by decide +kernel
private theorem block_3160 : block 3160 = true := by decide +kernel
private theorem block_3161 : block 3161 = true := by decide +kernel
private theorem block_3162 : block 3162 = true := by decide +kernel
private theorem block_3163 : block 3163 = true := by decide +kernel

theorem checked_S451 (b : ℕ) (hl : 3157 ≤ b) (hh : b < 3164) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3157 ∨ b = 3158 ∨ b = 3159 ∨ b = 3160 ∨ b = 3161 ∨ b = 3162 ∨ b = 3163 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3157
  · exact block_3158
  · exact block_3159
  · exact block_3160
  · exact block_3161
  · exact block_3162
  · exact block_3163

end BFAsymptotic.ExactNode.CachedNode15Sorted
