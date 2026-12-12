import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4746 : block 4746 = true := by decide +kernel
private theorem block_4747 : block 4747 = true := by decide +kernel
private theorem block_4748 : block 4748 = true := by decide +kernel
private theorem block_4749 : block 4749 = true := by decide +kernel
private theorem block_4750 : block 4750 = true := by decide +kernel
private theorem block_4751 : block 4751 = true := by decide +kernel
private theorem block_4752 : block 4752 = true := by decide +kernel
private theorem block_4753 : block 4753 = true := by decide +kernel
private theorem block_4754 : block 4754 = true := by decide +kernel
private theorem block_4755 : block 4755 = true := by decide +kernel
private theorem block_4756 : block 4756 = true := by decide +kernel
private theorem block_4757 : block 4757 = true := by decide +kernel
private theorem block_4758 : block 4758 = true := by decide +kernel
private theorem block_4759 : block 4759 = true := by decide +kernel

theorem checked_S339 (b : ℕ) (hl : 4746 ≤ b) (hh : b < 4760) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4746 ∨ b = 4747 ∨ b = 4748 ∨ b = 4749 ∨ b = 4750 ∨ b = 4751 ∨ b = 4752 ∨ b = 4753 ∨ b = 4754 ∨ b = 4755 ∨ b = 4756 ∨ b = 4757 ∨ b = 4758 ∨ b = 4759 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4746
  · exact block_4747
  · exact block_4748
  · exact block_4749
  · exact block_4750
  · exact block_4751
  · exact block_4752
  · exact block_4753
  · exact block_4754
  · exact block_4755
  · exact block_4756
  · exact block_4757
  · exact block_4758
  · exact block_4759

end BFAsymptotic.ExactNode.CachedNode22
