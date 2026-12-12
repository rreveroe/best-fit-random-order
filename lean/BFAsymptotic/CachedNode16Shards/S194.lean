import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1746 : block 1746 = true := by decide +kernel
private theorem block_1747 : block 1747 = true := by decide +kernel
private theorem block_1748 : block 1748 = true := by decide +kernel
private theorem block_1749 : block 1749 = true := by decide +kernel
private theorem block_1750 : block 1750 = true := by decide +kernel
private theorem block_1751 : block 1751 = true := by decide +kernel
private theorem block_1752 : block 1752 = true := by decide +kernel
private theorem block_1753 : block 1753 = true := by decide +kernel
private theorem block_1754 : block 1754 = true := by decide +kernel

theorem checked_S194 (b : ℕ) (hl : 1746 ≤ b) (hh : b < 1755) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1746 ∨ b = 1747 ∨ b = 1748 ∨ b = 1749 ∨ b = 1750 ∨ b = 1751 ∨ b = 1752 ∨ b = 1753 ∨ b = 1754 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1746
  · exact block_1747
  · exact block_1748
  · exact block_1749
  · exact block_1750
  · exact block_1751
  · exact block_1752
  · exact block_1753
  · exact block_1754

end BFAsymptotic.ExactNode.CachedNode16
