import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5712 : block 5712 = true := by decide +kernel
private theorem block_5713 : block 5713 = true := by decide +kernel
private theorem block_5714 : block 5714 = true := by decide +kernel
private theorem block_5715 : block 5715 = true := by decide +kernel
private theorem block_5716 : block 5716 = true := by decide +kernel
private theorem block_5717 : block 5717 = true := by decide +kernel
private theorem block_5718 : block 5718 = true := by decide +kernel
private theorem block_5719 : block 5719 = true := by decide +kernel
private theorem block_5720 : block 5720 = true := by decide +kernel
private theorem block_5721 : block 5721 = true := by decide +kernel
private theorem block_5722 : block 5722 = true := by decide +kernel
private theorem block_5723 : block 5723 = true := by decide +kernel
private theorem block_5724 : block 5724 = true := by decide +kernel
private theorem block_5725 : block 5725 = true := by decide +kernel

theorem checked_S408 (b : ℕ) (hl : 5712 ≤ b) (hh : b < 5726) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5712 ∨ b = 5713 ∨ b = 5714 ∨ b = 5715 ∨ b = 5716 ∨ b = 5717 ∨ b = 5718 ∨ b = 5719 ∨ b = 5720 ∨ b = 5721 ∨ b = 5722 ∨ b = 5723 ∨ b = 5724 ∨ b = 5725 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5712
  · exact block_5713
  · exact block_5714
  · exact block_5715
  · exact block_5716
  · exact block_5717
  · exact block_5718
  · exact block_5719
  · exact block_5720
  · exact block_5721
  · exact block_5722
  · exact block_5723
  · exact block_5724
  · exact block_5725

end BFAsymptotic.ExactNode.CachedNode22
