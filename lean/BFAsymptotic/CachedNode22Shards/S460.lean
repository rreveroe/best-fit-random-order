import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6440 : block 6440 = true := by decide +kernel
private theorem block_6441 : block 6441 = true := by decide +kernel
private theorem block_6442 : block 6442 = true := by decide +kernel
private theorem block_6443 : block 6443 = true := by decide +kernel
private theorem block_6444 : block 6444 = true := by decide +kernel
private theorem block_6445 : block 6445 = true := by decide +kernel
private theorem block_6446 : block 6446 = true := by decide +kernel
private theorem block_6447 : block 6447 = true := by decide +kernel
private theorem block_6448 : block 6448 = true := by decide +kernel
private theorem block_6449 : block 6449 = true := by decide +kernel
private theorem block_6450 : block 6450 = true := by decide +kernel
private theorem block_6451 : block 6451 = true := by decide +kernel
private theorem block_6452 : block 6452 = true := by decide +kernel
private theorem block_6453 : block 6453 = true := by decide +kernel

theorem checked_S460 (b : ℕ) (hl : 6440 ≤ b) (hh : b < 6454) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6440 ∨ b = 6441 ∨ b = 6442 ∨ b = 6443 ∨ b = 6444 ∨ b = 6445 ∨ b = 6446 ∨ b = 6447 ∨ b = 6448 ∨ b = 6449 ∨ b = 6450 ∨ b = 6451 ∨ b = 6452 ∨ b = 6453 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6440
  · exact block_6441
  · exact block_6442
  · exact block_6443
  · exact block_6444
  · exact block_6445
  · exact block_6446
  · exact block_6447
  · exact block_6448
  · exact block_6449
  · exact block_6450
  · exact block_6451
  · exact block_6452
  · exact block_6453

end BFAsymptotic.ExactNode.CachedNode22
