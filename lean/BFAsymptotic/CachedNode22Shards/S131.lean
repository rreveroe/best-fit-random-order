import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_1841 : block 1841 = true := by decide +kernel
private theorem block_1842 : block 1842 = true := by decide +kernel
private theorem block_1843 : block 1843 = true := by decide +kernel
private theorem block_1844 : block 1844 = true := by decide +kernel
private theorem block_1845 : block 1845 = true := by decide +kernel
private theorem block_1846 : block 1846 = true := by decide +kernel
private theorem block_1847 : block 1847 = true := by decide +kernel

theorem checked_S131 (b : ℕ) (hl : 1834 ≤ b) (hh : b < 1848) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1834 ∨ b = 1835 ∨ b = 1836 ∨ b = 1837 ∨ b = 1838 ∨ b = 1839 ∨ b = 1840 ∨ b = 1841 ∨ b = 1842 ∨ b = 1843 ∨ b = 1844 ∨ b = 1845 ∨ b = 1846 ∨ b = 1847 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1834
  · exact block_1835
  · exact block_1836
  · exact block_1837
  · exact block_1838
  · exact block_1839
  · exact block_1840
  · exact block_1841
  · exact block_1842
  · exact block_1843
  · exact block_1844
  · exact block_1845
  · exact block_1846
  · exact block_1847

end BFAsymptotic.ExactNode.CachedNode22
