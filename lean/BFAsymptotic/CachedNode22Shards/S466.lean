import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6524 : block 6524 = true := by decide +kernel
private theorem block_6525 : block 6525 = true := by decide +kernel
private theorem block_6526 : block 6526 = true := by decide +kernel
private theorem block_6527 : block 6527 = true := by decide +kernel
private theorem block_6528 : block 6528 = true := by decide +kernel
private theorem block_6529 : block 6529 = true := by decide +kernel
private theorem block_6530 : block 6530 = true := by decide +kernel
private theorem block_6531 : block 6531 = true := by decide +kernel
private theorem block_6532 : block 6532 = true := by decide +kernel
private theorem block_6533 : block 6533 = true := by decide +kernel
private theorem block_6534 : block 6534 = true := by decide +kernel
private theorem block_6535 : block 6535 = true := by decide +kernel
private theorem block_6536 : block 6536 = true := by decide +kernel
private theorem block_6537 : block 6537 = true := by decide +kernel

theorem checked_S466 (b : ℕ) (hl : 6524 ≤ b) (hh : b < 6538) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6524 ∨ b = 6525 ∨ b = 6526 ∨ b = 6527 ∨ b = 6528 ∨ b = 6529 ∨ b = 6530 ∨ b = 6531 ∨ b = 6532 ∨ b = 6533 ∨ b = 6534 ∨ b = 6535 ∨ b = 6536 ∨ b = 6537 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6524
  · exact block_6525
  · exact block_6526
  · exact block_6527
  · exact block_6528
  · exact block_6529
  · exact block_6530
  · exact block_6531
  · exact block_6532
  · exact block_6533
  · exact block_6534
  · exact block_6535
  · exact block_6536
  · exact block_6537

end BFAsymptotic.ExactNode.CachedNode22
