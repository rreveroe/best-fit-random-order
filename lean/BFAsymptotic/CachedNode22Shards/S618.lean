import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8652 : block 8652 = true := by decide +kernel
private theorem block_8653 : block 8653 = true := by decide +kernel
private theorem block_8654 : block 8654 = true := by decide +kernel
private theorem block_8655 : block 8655 = true := by decide +kernel
private theorem block_8656 : block 8656 = true := by decide +kernel
private theorem block_8657 : block 8657 = true := by decide +kernel
private theorem block_8658 : block 8658 = true := by decide +kernel
private theorem block_8659 : block 8659 = true := by decide +kernel
private theorem block_8660 : block 8660 = true := by decide +kernel
private theorem block_8661 : block 8661 = true := by decide +kernel
private theorem block_8662 : block 8662 = true := by decide +kernel
private theorem block_8663 : block 8663 = true := by decide +kernel
private theorem block_8664 : block 8664 = true := by decide +kernel
private theorem block_8665 : block 8665 = true := by decide +kernel

theorem checked_S618 (b : ℕ) (hl : 8652 ≤ b) (hh : b < 8666) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8652 ∨ b = 8653 ∨ b = 8654 ∨ b = 8655 ∨ b = 8656 ∨ b = 8657 ∨ b = 8658 ∨ b = 8659 ∨ b = 8660 ∨ b = 8661 ∨ b = 8662 ∨ b = 8663 ∨ b = 8664 ∨ b = 8665 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8652
  · exact block_8653
  · exact block_8654
  · exact block_8655
  · exact block_8656
  · exact block_8657
  · exact block_8658
  · exact block_8659
  · exact block_8660
  · exact block_8661
  · exact block_8662
  · exact block_8663
  · exact block_8664
  · exact block_8665

end BFAsymptotic.ExactNode.CachedNode22
