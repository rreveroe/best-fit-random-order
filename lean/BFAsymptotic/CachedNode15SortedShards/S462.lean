import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3234 : block 3234 = true := by decide +kernel
private theorem block_3235 : block 3235 = true := by decide +kernel
private theorem block_3236 : block 3236 = true := by decide +kernel
private theorem block_3237 : block 3237 = true := by decide +kernel
private theorem block_3238 : block 3238 = true := by decide +kernel
private theorem block_3239 : block 3239 = true := by decide +kernel
private theorem block_3240 : block 3240 = true := by decide +kernel

theorem checked_S462 (b : ℕ) (hl : 3234 ≤ b) (hh : b < 3241) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3234 ∨ b = 3235 ∨ b = 3236 ∨ b = 3237 ∨ b = 3238 ∨ b = 3239 ∨ b = 3240 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3234
  · exact block_3235
  · exact block_3236
  · exact block_3237
  · exact block_3238
  · exact block_3239
  · exact block_3240

end BFAsymptotic.ExactNode.CachedNode15Sorted
