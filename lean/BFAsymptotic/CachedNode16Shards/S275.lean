import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2475 : block 2475 = true := by decide +kernel
private theorem block_2476 : block 2476 = true := by decide +kernel
private theorem block_2477 : block 2477 = true := by decide +kernel
private theorem block_2478 : block 2478 = true := by decide +kernel
private theorem block_2479 : block 2479 = true := by decide +kernel
private theorem block_2480 : block 2480 = true := by decide +kernel
private theorem block_2481 : block 2481 = true := by decide +kernel
private theorem block_2482 : block 2482 = true := by decide +kernel
private theorem block_2483 : block 2483 = true := by decide +kernel

theorem checked_S275 (b : ℕ) (hl : 2475 ≤ b) (hh : b < 2484) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2475 ∨ b = 2476 ∨ b = 2477 ∨ b = 2478 ∨ b = 2479 ∨ b = 2480 ∨ b = 2481 ∨ b = 2482 ∨ b = 2483 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2475
  · exact block_2476
  · exact block_2477
  · exact block_2478
  · exact block_2479
  · exact block_2480
  · exact block_2481
  · exact block_2482
  · exact block_2483

end BFAsymptotic.ExactNode.CachedNode16
