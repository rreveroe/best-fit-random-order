import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5656 : block 5656 = true := by decide +kernel
private theorem block_5657 : block 5657 = true := by decide +kernel
private theorem block_5658 : block 5658 = true := by decide +kernel
private theorem block_5659 : block 5659 = true := by decide +kernel
private theorem block_5660 : block 5660 = true := by decide +kernel
private theorem block_5661 : block 5661 = true := by decide +kernel
private theorem block_5662 : block 5662 = true := by decide +kernel
private theorem block_5663 : block 5663 = true := by decide +kernel
private theorem block_5664 : block 5664 = true := by decide +kernel
private theorem block_5665 : block 5665 = true := by decide +kernel
private theorem block_5666 : block 5666 = true := by decide +kernel
private theorem block_5667 : block 5667 = true := by decide +kernel
private theorem block_5668 : block 5668 = true := by decide +kernel
private theorem block_5669 : block 5669 = true := by decide +kernel

theorem checked_S404 (b : ℕ) (hl : 5656 ≤ b) (hh : b < 5670) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5656 ∨ b = 5657 ∨ b = 5658 ∨ b = 5659 ∨ b = 5660 ∨ b = 5661 ∨ b = 5662 ∨ b = 5663 ∨ b = 5664 ∨ b = 5665 ∨ b = 5666 ∨ b = 5667 ∨ b = 5668 ∨ b = 5669 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5656
  · exact block_5657
  · exact block_5658
  · exact block_5659
  · exact block_5660
  · exact block_5661
  · exact block_5662
  · exact block_5663
  · exact block_5664
  · exact block_5665
  · exact block_5666
  · exact block_5667
  · exact block_5668
  · exact block_5669

end BFAsymptotic.ExactNode.CachedNode22
