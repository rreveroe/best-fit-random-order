import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6650 : block 6650 = true := by decide +kernel
private theorem block_6651 : block 6651 = true := by decide +kernel
private theorem block_6652 : block 6652 = true := by decide +kernel
private theorem block_6653 : block 6653 = true := by decide +kernel
private theorem block_6654 : block 6654 = true := by decide +kernel
private theorem block_6655 : block 6655 = true := by decide +kernel
private theorem block_6656 : block 6656 = true := by decide +kernel
private theorem block_6657 : block 6657 = true := by decide +kernel
private theorem block_6658 : block 6658 = true := by decide +kernel
private theorem block_6659 : block 6659 = true := by decide +kernel
private theorem block_6660 : block 6660 = true := by decide +kernel
private theorem block_6661 : block 6661 = true := by decide +kernel
private theorem block_6662 : block 6662 = true := by decide +kernel
private theorem block_6663 : block 6663 = true := by decide +kernel

theorem checked_S475 (b : ℕ) (hl : 6650 ≤ b) (hh : b < 6664) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6650 ∨ b = 6651 ∨ b = 6652 ∨ b = 6653 ∨ b = 6654 ∨ b = 6655 ∨ b = 6656 ∨ b = 6657 ∨ b = 6658 ∨ b = 6659 ∨ b = 6660 ∨ b = 6661 ∨ b = 6662 ∨ b = 6663 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6650
  · exact block_6651
  · exact block_6652
  · exact block_6653
  · exact block_6654
  · exact block_6655
  · exact block_6656
  · exact block_6657
  · exact block_6658
  · exact block_6659
  · exact block_6660
  · exact block_6661
  · exact block_6662
  · exact block_6663

end BFAsymptotic.ExactNode.CachedNode22
