import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1845 : block 1845 = true := by decide +kernel
private theorem block_1846 : block 1846 = true := by decide +kernel
private theorem block_1847 : block 1847 = true := by decide +kernel
private theorem block_1848 : block 1848 = true := by decide +kernel
private theorem block_1849 : block 1849 = true := by decide +kernel
private theorem block_1850 : block 1850 = true := by decide +kernel
private theorem block_1851 : block 1851 = true := by decide +kernel
private theorem block_1852 : block 1852 = true := by decide +kernel
private theorem block_1853 : block 1853 = true := by decide +kernel

theorem checked_S205 (b : ℕ) (hl : 1845 ≤ b) (hh : b < 1854) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1845 ∨ b = 1846 ∨ b = 1847 ∨ b = 1848 ∨ b = 1849 ∨ b = 1850 ∨ b = 1851 ∨ b = 1852 ∨ b = 1853 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1845
  · exact block_1846
  · exact block_1847
  · exact block_1848
  · exact block_1849
  · exact block_1850
  · exact block_1851
  · exact block_1852
  · exact block_1853

end BFAsymptotic.ExactNode.CachedNode16
