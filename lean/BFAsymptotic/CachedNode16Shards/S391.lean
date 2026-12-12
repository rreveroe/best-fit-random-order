import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3519 : block 3519 = true := by decide +kernel
private theorem block_3520 : block 3520 = true := by decide +kernel
private theorem block_3521 : block 3521 = true := by decide +kernel
private theorem block_3522 : block 3522 = true := by decide +kernel
private theorem block_3523 : block 3523 = true := by decide +kernel
private theorem block_3524 : block 3524 = true := by decide +kernel
private theorem block_3525 : block 3525 = true := by decide +kernel
private theorem block_3526 : block 3526 = true := by decide +kernel
private theorem block_3527 : block 3527 = true := by decide +kernel

theorem checked_S391 (b : ℕ) (hl : 3519 ≤ b) (hh : b < 3528) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3519 ∨ b = 3520 ∨ b = 3521 ∨ b = 3522 ∨ b = 3523 ∨ b = 3524 ∨ b = 3525 ∨ b = 3526 ∨ b = 3527 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3519
  · exact block_3520
  · exact block_3521
  · exact block_3522
  · exact block_3523
  · exact block_3524
  · exact block_3525
  · exact block_3526
  · exact block_3527

end BFAsymptotic.ExactNode.CachedNode16
