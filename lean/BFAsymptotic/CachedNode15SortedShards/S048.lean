import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_336 : block 336 = true := by decide +kernel
private theorem block_337 : block 337 = true := by decide +kernel
private theorem block_338 : block 338 = true := by decide +kernel
private theorem block_339 : block 339 = true := by decide +kernel
private theorem block_340 : block 340 = true := by decide +kernel
private theorem block_341 : block 341 = true := by decide +kernel
private theorem block_342 : block 342 = true := by decide +kernel

theorem checked_S048 (b : ℕ) (hl : 336 ≤ b) (hh : b < 343) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 336 ∨ b = 337 ∨ b = 338 ∨ b = 339 ∨ b = 340 ∨ b = 341 ∨ b = 342 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_336
  · exact block_337
  · exact block_338
  · exact block_339
  · exact block_340
  · exact block_341
  · exact block_342

end BFAsymptotic.ExactNode.CachedNode15Sorted
