import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2254 : block 2254 = true := by decide +kernel
private theorem block_2255 : block 2255 = true := by decide +kernel
private theorem block_2256 : block 2256 = true := by decide +kernel
private theorem block_2257 : block 2257 = true := by decide +kernel
private theorem block_2258 : block 2258 = true := by decide +kernel
private theorem block_2259 : block 2259 = true := by decide +kernel
private theorem block_2260 : block 2260 = true := by decide +kernel

theorem checked_S322 (b : ℕ) (hl : 2254 ≤ b) (hh : b < 2261) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2254 ∨ b = 2255 ∨ b = 2256 ∨ b = 2257 ∨ b = 2258 ∨ b = 2259 ∨ b = 2260 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2254
  · exact block_2255
  · exact block_2256
  · exact block_2257
  · exact block_2258
  · exact block_2259
  · exact block_2260

end BFAsymptotic.ExactNode.CachedNode15Sorted
