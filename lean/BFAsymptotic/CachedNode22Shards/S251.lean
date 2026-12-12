import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3514 : block 3514 = true := by decide +kernel
private theorem block_3515 : block 3515 = true := by decide +kernel
private theorem block_3516 : block 3516 = true := by decide +kernel
private theorem block_3517 : block 3517 = true := by decide +kernel
private theorem block_3518 : block 3518 = true := by decide +kernel
private theorem block_3519 : block 3519 = true := by decide +kernel
private theorem block_3520 : block 3520 = true := by decide +kernel
private theorem block_3521 : block 3521 = true := by decide +kernel
private theorem block_3522 : block 3522 = true := by decide +kernel
private theorem block_3523 : block 3523 = true := by decide +kernel
private theorem block_3524 : block 3524 = true := by decide +kernel
private theorem block_3525 : block 3525 = true := by decide +kernel
private theorem block_3526 : block 3526 = true := by decide +kernel
private theorem block_3527 : block 3527 = true := by decide +kernel

theorem checked_S251 (b : ℕ) (hl : 3514 ≤ b) (hh : b < 3528) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3514 ∨ b = 3515 ∨ b = 3516 ∨ b = 3517 ∨ b = 3518 ∨ b = 3519 ∨ b = 3520 ∨ b = 3521 ∨ b = 3522 ∨ b = 3523 ∨ b = 3524 ∨ b = 3525 ∨ b = 3526 ∨ b = 3527 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3514
  · exact block_3515
  · exact block_3516
  · exact block_3517
  · exact block_3518
  · exact block_3519
  · exact block_3520
  · exact block_3521
  · exact block_3522
  · exact block_3523
  · exact block_3524
  · exact block_3525
  · exact block_3526
  · exact block_3527

end BFAsymptotic.ExactNode.CachedNode22
