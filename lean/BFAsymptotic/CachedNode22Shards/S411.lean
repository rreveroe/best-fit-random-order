import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5754 : block 5754 = true := by decide +kernel
private theorem block_5755 : block 5755 = true := by decide +kernel
private theorem block_5756 : block 5756 = true := by decide +kernel
private theorem block_5757 : block 5757 = true := by decide +kernel
private theorem block_5758 : block 5758 = true := by decide +kernel
private theorem block_5759 : block 5759 = true := by decide +kernel
private theorem block_5760 : block 5760 = true := by decide +kernel
private theorem block_5761 : block 5761 = true := by decide +kernel
private theorem block_5762 : block 5762 = true := by decide +kernel
private theorem block_5763 : block 5763 = true := by decide +kernel
private theorem block_5764 : block 5764 = true := by decide +kernel
private theorem block_5765 : block 5765 = true := by decide +kernel
private theorem block_5766 : block 5766 = true := by decide +kernel
private theorem block_5767 : block 5767 = true := by decide +kernel

theorem checked_S411 (b : ℕ) (hl : 5754 ≤ b) (hh : b < 5768) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5754 ∨ b = 5755 ∨ b = 5756 ∨ b = 5757 ∨ b = 5758 ∨ b = 5759 ∨ b = 5760 ∨ b = 5761 ∨ b = 5762 ∨ b = 5763 ∨ b = 5764 ∨ b = 5765 ∨ b = 5766 ∨ b = 5767 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5754
  · exact block_5755
  · exact block_5756
  · exact block_5757
  · exact block_5758
  · exact block_5759
  · exact block_5760
  · exact block_5761
  · exact block_5762
  · exact block_5763
  · exact block_5764
  · exact block_5765
  · exact block_5766
  · exact block_5767

end BFAsymptotic.ExactNode.CachedNode22
