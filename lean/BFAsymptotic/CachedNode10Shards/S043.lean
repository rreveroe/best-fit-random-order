import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_344 : block 344 = true := by decide +kernel
private theorem block_345 : block 345 = true := by decide +kernel
private theorem block_346 : block 346 = true := by decide +kernel
private theorem block_347 : block 347 = true := by decide +kernel
private theorem block_348 : block 348 = true := by decide +kernel
private theorem block_349 : block 349 = true := by decide +kernel
private theorem block_350 : block 350 = true := by decide +kernel
private theorem block_351 : block 351 = true := by decide +kernel

theorem checked_S043 (b : ℕ) (hl : 344 ≤ b) (hh : b < 352) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 344 ∨ b = 345 ∨ b = 346 ∨ b = 347 ∨ b = 348 ∨ b = 349 ∨ b = 350 ∨ b = 351 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_344
  · exact block_345
  · exact block_346
  · exact block_347
  · exact block_348
  · exact block_349
  · exact block_350
  · exact block_351

end BFAsymptotic.ExactNode.CachedNode10
