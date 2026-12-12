import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_405 : block 405 = true := by decide +kernel
private theorem block_406 : block 406 = true := by decide +kernel
private theorem block_407 : block 407 = true := by decide +kernel
private theorem block_408 : block 408 = true := by decide +kernel
private theorem block_409 : block 409 = true := by decide +kernel
private theorem block_410 : block 410 = true := by decide +kernel
private theorem block_411 : block 411 = true := by decide +kernel
private theorem block_412 : block 412 = true := by decide +kernel
private theorem block_413 : block 413 = true := by decide +kernel

theorem checked_S045 (b : ℕ) (hl : 405 ≤ b) (hh : b < 414) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 405 ∨ b = 406 ∨ b = 407 ∨ b = 408 ∨ b = 409 ∨ b = 410 ∨ b = 411 ∨ b = 412 ∨ b = 413 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_405
  · exact block_406
  · exact block_407
  · exact block_408
  · exact block_409
  · exact block_410
  · exact block_411
  · exact block_412
  · exact block_413

end BFAsymptotic.ExactNode.CachedNode16
