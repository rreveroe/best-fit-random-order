import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1834 : block 1834 = true := by decide +kernel
private theorem block_1835 : block 1835 = true := by decide +kernel
private theorem block_1836 : block 1836 = true := by decide +kernel
private theorem block_1837 : block 1837 = true := by decide +kernel
private theorem block_1838 : block 1838 = true := by decide +kernel
private theorem block_1839 : block 1839 = true := by decide +kernel
private theorem block_1840 : block 1840 = true := by decide +kernel

theorem checked_S262 (b : ℕ) (hl : 1834 ≤ b) (hh : b < 1841) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1834 ∨ b = 1835 ∨ b = 1836 ∨ b = 1837 ∨ b = 1838 ∨ b = 1839 ∨ b = 1840 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1834
  · exact block_1835
  · exact block_1836
  · exact block_1837
  · exact block_1838
  · exact block_1839
  · exact block_1840

end BFAsymptotic.ExactNode.CachedNode15Sorted
