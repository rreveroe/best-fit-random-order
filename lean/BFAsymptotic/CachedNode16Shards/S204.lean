import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1836 : block 1836 = true := by decide +kernel
private theorem block_1837 : block 1837 = true := by decide +kernel
private theorem block_1838 : block 1838 = true := by decide +kernel
private theorem block_1839 : block 1839 = true := by decide +kernel
private theorem block_1840 : block 1840 = true := by decide +kernel
private theorem block_1841 : block 1841 = true := by decide +kernel
private theorem block_1842 : block 1842 = true := by decide +kernel
private theorem block_1843 : block 1843 = true := by decide +kernel
private theorem block_1844 : block 1844 = true := by decide +kernel

theorem checked_S204 (b : ℕ) (hl : 1836 ≤ b) (hh : b < 1845) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1836 ∨ b = 1837 ∨ b = 1838 ∨ b = 1839 ∨ b = 1840 ∨ b = 1841 ∨ b = 1842 ∨ b = 1843 ∨ b = 1844 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1836
  · exact block_1837
  · exact block_1838
  · exact block_1839
  · exact block_1840
  · exact block_1841
  · exact block_1842
  · exact block_1843
  · exact block_1844

end BFAsymptotic.ExactNode.CachedNode16
