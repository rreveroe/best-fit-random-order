import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3227 : block 3227 = true := by decide +kernel
private theorem block_3228 : block 3228 = true := by decide +kernel
private theorem block_3229 : block 3229 = true := by decide +kernel
private theorem block_3230 : block 3230 = true := by decide +kernel
private theorem block_3231 : block 3231 = true := by decide +kernel
private theorem block_3232 : block 3232 = true := by decide +kernel
private theorem block_3233 : block 3233 = true := by decide +kernel

theorem checked_S461 (b : ℕ) (hl : 3227 ≤ b) (hh : b < 3234) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3227 ∨ b = 3228 ∨ b = 3229 ∨ b = 3230 ∨ b = 3231 ∨ b = 3232 ∨ b = 3233 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3227
  · exact block_3228
  · exact block_3229
  · exact block_3230
  · exact block_3231
  · exact block_3232
  · exact block_3233

end BFAsymptotic.ExactNode.CachedNode15Sorted
