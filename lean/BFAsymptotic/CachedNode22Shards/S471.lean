import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6594 : block 6594 = true := by decide +kernel
private theorem block_6595 : block 6595 = true := by decide +kernel
private theorem block_6596 : block 6596 = true := by decide +kernel
private theorem block_6597 : block 6597 = true := by decide +kernel
private theorem block_6598 : block 6598 = true := by decide +kernel
private theorem block_6599 : block 6599 = true := by decide +kernel
private theorem block_6600 : block 6600 = true := by decide +kernel
private theorem block_6601 : block 6601 = true := by decide +kernel
private theorem block_6602 : block 6602 = true := by decide +kernel
private theorem block_6603 : block 6603 = true := by decide +kernel
private theorem block_6604 : block 6604 = true := by decide +kernel
private theorem block_6605 : block 6605 = true := by decide +kernel
private theorem block_6606 : block 6606 = true := by decide +kernel
private theorem block_6607 : block 6607 = true := by decide +kernel

theorem checked_S471 (b : ℕ) (hl : 6594 ≤ b) (hh : b < 6608) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6594 ∨ b = 6595 ∨ b = 6596 ∨ b = 6597 ∨ b = 6598 ∨ b = 6599 ∨ b = 6600 ∨ b = 6601 ∨ b = 6602 ∨ b = 6603 ∨ b = 6604 ∨ b = 6605 ∨ b = 6606 ∨ b = 6607 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6594
  · exact block_6595
  · exact block_6596
  · exact block_6597
  · exact block_6598
  · exact block_6599
  · exact block_6600
  · exact block_6601
  · exact block_6602
  · exact block_6603
  · exact block_6604
  · exact block_6605
  · exact block_6606
  · exact block_6607

end BFAsymptotic.ExactNode.CachedNode22
