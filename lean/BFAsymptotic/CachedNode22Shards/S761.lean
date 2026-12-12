import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10654 : block 10654 = true := by decide +kernel
private theorem block_10655 : block 10655 = true := by decide +kernel
private theorem block_10656 : block 10656 = true := by decide +kernel
private theorem block_10657 : block 10657 = true := by decide +kernel
private theorem block_10658 : block 10658 = true := by decide +kernel
private theorem block_10659 : block 10659 = true := by decide +kernel
private theorem block_10660 : block 10660 = true := by decide +kernel
private theorem block_10661 : block 10661 = true := by decide +kernel
private theorem block_10662 : block 10662 = true := by decide +kernel
private theorem block_10663 : block 10663 = true := by decide +kernel
private theorem block_10664 : block 10664 = true := by decide +kernel
private theorem block_10665 : block 10665 = true := by decide +kernel
private theorem block_10666 : block 10666 = true := by decide +kernel
private theorem block_10667 : block 10667 = true := by decide +kernel

theorem checked_S761 (b : ℕ) (hl : 10654 ≤ b) (hh : b < 10668) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10654 ∨ b = 10655 ∨ b = 10656 ∨ b = 10657 ∨ b = 10658 ∨ b = 10659 ∨ b = 10660 ∨ b = 10661 ∨ b = 10662 ∨ b = 10663 ∨ b = 10664 ∨ b = 10665 ∨ b = 10666 ∨ b = 10667 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10654
  · exact block_10655
  · exact block_10656
  · exact block_10657
  · exact block_10658
  · exact block_10659
  · exact block_10660
  · exact block_10661
  · exact block_10662
  · exact block_10663
  · exact block_10664
  · exact block_10665
  · exact block_10666
  · exact block_10667

end BFAsymptotic.ExactNode.CachedNode22
