import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8470 : block 8470 = true := by decide +kernel
private theorem block_8471 : block 8471 = true := by decide +kernel
private theorem block_8472 : block 8472 = true := by decide +kernel
private theorem block_8473 : block 8473 = true := by decide +kernel
private theorem block_8474 : block 8474 = true := by decide +kernel
private theorem block_8475 : block 8475 = true := by decide +kernel
private theorem block_8476 : block 8476 = true := by decide +kernel
private theorem block_8477 : block 8477 = true := by decide +kernel
private theorem block_8478 : block 8478 = true := by decide +kernel
private theorem block_8479 : block 8479 = true := by decide +kernel
private theorem block_8480 : block 8480 = true := by decide +kernel
private theorem block_8481 : block 8481 = true := by decide +kernel
private theorem block_8482 : block 8482 = true := by decide +kernel
private theorem block_8483 : block 8483 = true := by decide +kernel

theorem checked_S605 (b : ℕ) (hl : 8470 ≤ b) (hh : b < 8484) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8470 ∨ b = 8471 ∨ b = 8472 ∨ b = 8473 ∨ b = 8474 ∨ b = 8475 ∨ b = 8476 ∨ b = 8477 ∨ b = 8478 ∨ b = 8479 ∨ b = 8480 ∨ b = 8481 ∨ b = 8482 ∨ b = 8483 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8470
  · exact block_8471
  · exact block_8472
  · exact block_8473
  · exact block_8474
  · exact block_8475
  · exact block_8476
  · exact block_8477
  · exact block_8478
  · exact block_8479
  · exact block_8480
  · exact block_8481
  · exact block_8482
  · exact block_8483

end BFAsymptotic.ExactNode.CachedNode22
