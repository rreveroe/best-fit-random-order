import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6482 : block 6482 = true := by decide +kernel
private theorem block_6483 : block 6483 = true := by decide +kernel
private theorem block_6484 : block 6484 = true := by decide +kernel
private theorem block_6485 : block 6485 = true := by decide +kernel
private theorem block_6486 : block 6486 = true := by decide +kernel
private theorem block_6487 : block 6487 = true := by decide +kernel
private theorem block_6488 : block 6488 = true := by decide +kernel
private theorem block_6489 : block 6489 = true := by decide +kernel
private theorem block_6490 : block 6490 = true := by decide +kernel
private theorem block_6491 : block 6491 = true := by decide +kernel
private theorem block_6492 : block 6492 = true := by decide +kernel
private theorem block_6493 : block 6493 = true := by decide +kernel
private theorem block_6494 : block 6494 = true := by decide +kernel
private theorem block_6495 : block 6495 = true := by decide +kernel

theorem checked_S463 (b : ℕ) (hl : 6482 ≤ b) (hh : b < 6496) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6482 ∨ b = 6483 ∨ b = 6484 ∨ b = 6485 ∨ b = 6486 ∨ b = 6487 ∨ b = 6488 ∨ b = 6489 ∨ b = 6490 ∨ b = 6491 ∨ b = 6492 ∨ b = 6493 ∨ b = 6494 ∨ b = 6495 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6482
  · exact block_6483
  · exact block_6484
  · exact block_6485
  · exact block_6486
  · exact block_6487
  · exact block_6488
  · exact block_6489
  · exact block_6490
  · exact block_6491
  · exact block_6492
  · exact block_6493
  · exact block_6494
  · exact block_6495

end BFAsymptotic.ExactNode.CachedNode22
