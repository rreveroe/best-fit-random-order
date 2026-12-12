import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2448 : block 2448 = true := by decide +kernel
private theorem block_2449 : block 2449 = true := by decide +kernel
private theorem block_2450 : block 2450 = true := by decide +kernel
private theorem block_2451 : block 2451 = true := by decide +kernel
private theorem block_2452 : block 2452 = true := by decide +kernel
private theorem block_2453 : block 2453 = true := by decide +kernel
private theorem block_2454 : block 2454 = true := by decide +kernel
private theorem block_2455 : block 2455 = true := by decide +kernel
private theorem block_2456 : block 2456 = true := by decide +kernel

theorem checked_S272 (b : ℕ) (hl : 2448 ≤ b) (hh : b < 2457) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2448 ∨ b = 2449 ∨ b = 2450 ∨ b = 2451 ∨ b = 2452 ∨ b = 2453 ∨ b = 2454 ∨ b = 2455 ∨ b = 2456 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2448
  · exact block_2449
  · exact block_2450
  · exact block_2451
  · exact block_2452
  · exact block_2453
  · exact block_2454
  · exact block_2455
  · exact block_2456

end BFAsymptotic.ExactNode.CachedNode16
