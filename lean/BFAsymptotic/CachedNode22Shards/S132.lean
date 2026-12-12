import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1848 : block 1848 = true := by decide +kernel
private theorem block_1849 : block 1849 = true := by decide +kernel
private theorem block_1850 : block 1850 = true := by decide +kernel
private theorem block_1851 : block 1851 = true := by decide +kernel
private theorem block_1852 : block 1852 = true := by decide +kernel
private theorem block_1853 : block 1853 = true := by decide +kernel
private theorem block_1854 : block 1854 = true := by decide +kernel
private theorem block_1855 : block 1855 = true := by decide +kernel
private theorem block_1856 : block 1856 = true := by decide +kernel
private theorem block_1857 : block 1857 = true := by decide +kernel
private theorem block_1858 : block 1858 = true := by decide +kernel
private theorem block_1859 : block 1859 = true := by decide +kernel
private theorem block_1860 : block 1860 = true := by decide +kernel
private theorem block_1861 : block 1861 = true := by decide +kernel

theorem checked_S132 (b : ℕ) (hl : 1848 ≤ b) (hh : b < 1862) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1848 ∨ b = 1849 ∨ b = 1850 ∨ b = 1851 ∨ b = 1852 ∨ b = 1853 ∨ b = 1854 ∨ b = 1855 ∨ b = 1856 ∨ b = 1857 ∨ b = 1858 ∨ b = 1859 ∨ b = 1860 ∨ b = 1861 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1848
  · exact block_1849
  · exact block_1850
  · exact block_1851
  · exact block_1852
  · exact block_1853
  · exact block_1854
  · exact block_1855
  · exact block_1856
  · exact block_1857
  · exact block_1858
  · exact block_1859
  · exact block_1860
  · exact block_1861

end BFAsymptotic.ExactNode.CachedNode22
