import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2240 : block 2240 = true := by decide +kernel
private theorem block_2241 : block 2241 = true := by decide +kernel
private theorem block_2242 : block 2242 = true := by decide +kernel
private theorem block_2243 : block 2243 = true := by decide +kernel
private theorem block_2244 : block 2244 = true := by decide +kernel
private theorem block_2245 : block 2245 = true := by decide +kernel
private theorem block_2246 : block 2246 = true := by decide +kernel

theorem checked_S320 (b : ℕ) (hl : 2240 ≤ b) (hh : b < 2247) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2240 ∨ b = 2241 ∨ b = 2242 ∨ b = 2243 ∨ b = 2244 ∨ b = 2245 ∨ b = 2246 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2240
  · exact block_2241
  · exact block_2242
  · exact block_2243
  · exact block_2244
  · exact block_2245
  · exact block_2246

end BFAsymptotic.ExactNode.CachedNode15Sorted
