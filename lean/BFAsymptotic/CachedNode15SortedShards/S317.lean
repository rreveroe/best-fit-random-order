import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2219 : block 2219 = true := by decide +kernel
private theorem block_2220 : block 2220 = true := by decide +kernel
private theorem block_2221 : block 2221 = true := by decide +kernel
private theorem block_2222 : block 2222 = true := by decide +kernel
private theorem block_2223 : block 2223 = true := by decide +kernel
private theorem block_2224 : block 2224 = true := by decide +kernel
private theorem block_2225 : block 2225 = true := by decide +kernel

theorem checked_S317 (b : ℕ) (hl : 2219 ≤ b) (hh : b < 2226) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2219 ∨ b = 2220 ∨ b = 2221 ∨ b = 2222 ∨ b = 2223 ∨ b = 2224 ∨ b = 2225 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2219
  · exact block_2220
  · exact block_2221
  · exact block_2222
  · exact block_2223
  · exact block_2224
  · exact block_2225

end BFAsymptotic.ExactNode.CachedNode15Sorted
