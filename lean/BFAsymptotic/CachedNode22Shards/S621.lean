import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8694 : block 8694 = true := by decide +kernel
private theorem block_8695 : block 8695 = true := by decide +kernel
private theorem block_8696 : block 8696 = true := by decide +kernel
private theorem block_8697 : block 8697 = true := by decide +kernel
private theorem block_8698 : block 8698 = true := by decide +kernel
private theorem block_8699 : block 8699 = true := by decide +kernel
private theorem block_8700 : block 8700 = true := by decide +kernel
private theorem block_8701 : block 8701 = true := by decide +kernel
private theorem block_8702 : block 8702 = true := by decide +kernel
private theorem block_8703 : block 8703 = true := by decide +kernel
private theorem block_8704 : block 8704 = true := by decide +kernel
private theorem block_8705 : block 8705 = true := by decide +kernel
private theorem block_8706 : block 8706 = true := by decide +kernel
private theorem block_8707 : block 8707 = true := by decide +kernel

theorem checked_S621 (b : ℕ) (hl : 8694 ≤ b) (hh : b < 8708) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8694 ∨ b = 8695 ∨ b = 8696 ∨ b = 8697 ∨ b = 8698 ∨ b = 8699 ∨ b = 8700 ∨ b = 8701 ∨ b = 8702 ∨ b = 8703 ∨ b = 8704 ∨ b = 8705 ∨ b = 8706 ∨ b = 8707 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8694
  · exact block_8695
  · exact block_8696
  · exact block_8697
  · exact block_8698
  · exact block_8699
  · exact block_8700
  · exact block_8701
  · exact block_8702
  · exact block_8703
  · exact block_8704
  · exact block_8705
  · exact block_8706
  · exact block_8707

end BFAsymptotic.ExactNode.CachedNode22
