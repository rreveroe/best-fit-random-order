import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6454 : block 6454 = true := by decide +kernel
private theorem block_6455 : block 6455 = true := by decide +kernel
private theorem block_6456 : block 6456 = true := by decide +kernel
private theorem block_6457 : block 6457 = true := by decide +kernel
private theorem block_6458 : block 6458 = true := by decide +kernel
private theorem block_6459 : block 6459 = true := by decide +kernel
private theorem block_6460 : block 6460 = true := by decide +kernel
private theorem block_6461 : block 6461 = true := by decide +kernel
private theorem block_6462 : block 6462 = true := by decide +kernel
private theorem block_6463 : block 6463 = true := by decide +kernel
private theorem block_6464 : block 6464 = true := by decide +kernel
private theorem block_6465 : block 6465 = true := by decide +kernel
private theorem block_6466 : block 6466 = true := by decide +kernel
private theorem block_6467 : block 6467 = true := by decide +kernel

theorem checked_S461 (b : ℕ) (hl : 6454 ≤ b) (hh : b < 6468) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6454 ∨ b = 6455 ∨ b = 6456 ∨ b = 6457 ∨ b = 6458 ∨ b = 6459 ∨ b = 6460 ∨ b = 6461 ∨ b = 6462 ∨ b = 6463 ∨ b = 6464 ∨ b = 6465 ∨ b = 6466 ∨ b = 6467 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6454
  · exact block_6455
  · exact block_6456
  · exact block_6457
  · exact block_6458
  · exact block_6459
  · exact block_6460
  · exact block_6461
  · exact block_6462
  · exact block_6463
  · exact block_6464
  · exact block_6465
  · exact block_6466
  · exact block_6467

end BFAsymptotic.ExactNode.CachedNode22
