import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_423 : block 423 = true := by decide +kernel
private theorem block_424 : block 424 = true := by decide +kernel
private theorem block_425 : block 425 = true := by decide +kernel
private theorem block_426 : block 426 = true := by decide +kernel
private theorem block_427 : block 427 = true := by decide +kernel
private theorem block_428 : block 428 = true := by decide +kernel
private theorem block_429 : block 429 = true := by decide +kernel
private theorem block_430 : block 430 = true := by decide +kernel
private theorem block_431 : block 431 = true := by decide +kernel

theorem checked_S047 (b : ℕ) (hl : 423 ≤ b) (hh : b < 432) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 423 ∨ b = 424 ∨ b = 425 ∨ b = 426 ∨ b = 427 ∨ b = 428 ∨ b = 429 ∨ b = 430 ∨ b = 431 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_423
  · exact block_424
  · exact block_425
  · exact block_426
  · exact block_427
  · exact block_428
  · exact block_429
  · exact block_430
  · exact block_431

end BFAsymptotic.ExactNode.CachedNode16
