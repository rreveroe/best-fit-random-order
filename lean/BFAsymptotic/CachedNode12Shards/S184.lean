import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1840 : block 1840 = true := by decide +kernel
private theorem block_1841 : block 1841 = true := by decide +kernel
private theorem block_1842 : block 1842 = true := by decide +kernel
private theorem block_1843 : block 1843 = true := by decide +kernel
private theorem block_1844 : block 1844 = true := by decide +kernel
private theorem block_1845 : block 1845 = true := by decide +kernel
private theorem block_1846 : block 1846 = true := by decide +kernel
private theorem block_1847 : block 1847 = true := by decide +kernel
private theorem block_1848 : block 1848 = true := by decide +kernel
private theorem block_1849 : block 1849 = true := by decide +kernel

theorem checked_S184 (b : ℕ) (hl : 1840 ≤ b) (hh : b < 1850) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1840 ∨ b = 1841 ∨ b = 1842 ∨ b = 1843 ∨ b = 1844 ∨ b = 1845 ∨ b = 1846 ∨ b = 1847 ∨ b = 1848 ∨ b = 1849 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1840
  · exact block_1841
  · exact block_1842
  · exact block_1843
  · exact block_1844
  · exact block_1845
  · exact block_1846
  · exact block_1847
  · exact block_1848
  · exact block_1849

end BFAsymptotic.ExactNode.CachedNode12
