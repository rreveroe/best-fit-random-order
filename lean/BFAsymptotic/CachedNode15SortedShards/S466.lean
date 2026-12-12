import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3262 : block 3262 = true := by decide +kernel
private theorem block_3263 : block 3263 = true := by decide +kernel
private theorem block_3264 : block 3264 = true := by decide +kernel
private theorem block_3265 : block 3265 = true := by decide +kernel
private theorem block_3266 : block 3266 = true := by decide +kernel
private theorem block_3267 : block 3267 = true := by decide +kernel
private theorem block_3268 : block 3268 = true := by decide +kernel

theorem checked_S466 (b : ℕ) (hl : 3262 ≤ b) (hh : b < 3269) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3262 ∨ b = 3263 ∨ b = 3264 ∨ b = 3265 ∨ b = 3266 ∨ b = 3267 ∨ b = 3268 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3262
  · exact block_3263
  · exact block_3264
  · exact block_3265
  · exact block_3266
  · exact block_3267
  · exact block_3268

end BFAsymptotic.ExactNode.CachedNode15Sorted
