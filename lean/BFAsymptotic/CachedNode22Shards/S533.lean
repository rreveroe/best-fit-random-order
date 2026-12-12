import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7462 : block 7462 = true := by decide +kernel
private theorem block_7463 : block 7463 = true := by decide +kernel
private theorem block_7464 : block 7464 = true := by decide +kernel
private theorem block_7465 : block 7465 = true := by decide +kernel
private theorem block_7466 : block 7466 = true := by decide +kernel
private theorem block_7467 : block 7467 = true := by decide +kernel
private theorem block_7468 : block 7468 = true := by decide +kernel
private theorem block_7469 : block 7469 = true := by decide +kernel
private theorem block_7470 : block 7470 = true := by decide +kernel
private theorem block_7471 : block 7471 = true := by decide +kernel
private theorem block_7472 : block 7472 = true := by decide +kernel
private theorem block_7473 : block 7473 = true := by decide +kernel
private theorem block_7474 : block 7474 = true := by decide +kernel
private theorem block_7475 : block 7475 = true := by decide +kernel

theorem checked_S533 (b : ℕ) (hl : 7462 ≤ b) (hh : b < 7476) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7462 ∨ b = 7463 ∨ b = 7464 ∨ b = 7465 ∨ b = 7466 ∨ b = 7467 ∨ b = 7468 ∨ b = 7469 ∨ b = 7470 ∨ b = 7471 ∨ b = 7472 ∨ b = 7473 ∨ b = 7474 ∨ b = 7475 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7462
  · exact block_7463
  · exact block_7464
  · exact block_7465
  · exact block_7466
  · exact block_7467
  · exact block_7468
  · exact block_7469
  · exact block_7470
  · exact block_7471
  · exact block_7472
  · exact block_7473
  · exact block_7474
  · exact block_7475

end BFAsymptotic.ExactNode.CachedNode22
