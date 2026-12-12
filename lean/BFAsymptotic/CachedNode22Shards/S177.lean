import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2478 : block 2478 = true := by decide +kernel
private theorem block_2479 : block 2479 = true := by decide +kernel
private theorem block_2480 : block 2480 = true := by decide +kernel
private theorem block_2481 : block 2481 = true := by decide +kernel
private theorem block_2482 : block 2482 = true := by decide +kernel
private theorem block_2483 : block 2483 = true := by decide +kernel
private theorem block_2484 : block 2484 = true := by decide +kernel
private theorem block_2485 : block 2485 = true := by decide +kernel
private theorem block_2486 : block 2486 = true := by decide +kernel
private theorem block_2487 : block 2487 = true := by decide +kernel
private theorem block_2488 : block 2488 = true := by decide +kernel
private theorem block_2489 : block 2489 = true := by decide +kernel
private theorem block_2490 : block 2490 = true := by decide +kernel
private theorem block_2491 : block 2491 = true := by decide +kernel

theorem checked_S177 (b : ℕ) (hl : 2478 ≤ b) (hh : b < 2492) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2478 ∨ b = 2479 ∨ b = 2480 ∨ b = 2481 ∨ b = 2482 ∨ b = 2483 ∨ b = 2484 ∨ b = 2485 ∨ b = 2486 ∨ b = 2487 ∨ b = 2488 ∨ b = 2489 ∨ b = 2490 ∨ b = 2491 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2478
  · exact block_2479
  · exact block_2480
  · exact block_2481
  · exact block_2482
  · exact block_2483
  · exact block_2484
  · exact block_2485
  · exact block_2486
  · exact block_2487
  · exact block_2488
  · exact block_2489
  · exact block_2490
  · exact block_2491

end BFAsymptotic.ExactNode.CachedNode22
