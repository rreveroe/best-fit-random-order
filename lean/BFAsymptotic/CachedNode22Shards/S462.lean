import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6468 : block 6468 = true := by decide +kernel
private theorem block_6469 : block 6469 = true := by decide +kernel
private theorem block_6470 : block 6470 = true := by decide +kernel
private theorem block_6471 : block 6471 = true := by decide +kernel
private theorem block_6472 : block 6472 = true := by decide +kernel
private theorem block_6473 : block 6473 = true := by decide +kernel
private theorem block_6474 : block 6474 = true := by decide +kernel
private theorem block_6475 : block 6475 = true := by decide +kernel
private theorem block_6476 : block 6476 = true := by decide +kernel
private theorem block_6477 : block 6477 = true := by decide +kernel
private theorem block_6478 : block 6478 = true := by decide +kernel
private theorem block_6479 : block 6479 = true := by decide +kernel
private theorem block_6480 : block 6480 = true := by decide +kernel
private theorem block_6481 : block 6481 = true := by decide +kernel

theorem checked_S462 (b : ℕ) (hl : 6468 ≤ b) (hh : b < 6482) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6468 ∨ b = 6469 ∨ b = 6470 ∨ b = 6471 ∨ b = 6472 ∨ b = 6473 ∨ b = 6474 ∨ b = 6475 ∨ b = 6476 ∨ b = 6477 ∨ b = 6478 ∨ b = 6479 ∨ b = 6480 ∨ b = 6481 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6468
  · exact block_6469
  · exact block_6470
  · exact block_6471
  · exact block_6472
  · exact block_6473
  · exact block_6474
  · exact block_6475
  · exact block_6476
  · exact block_6477
  · exact block_6478
  · exact block_6479
  · exact block_6480
  · exact block_6481

end BFAsymptotic.ExactNode.CachedNode22
