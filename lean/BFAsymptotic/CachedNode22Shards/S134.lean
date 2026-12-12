import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1876 : block 1876 = true := by decide +kernel
private theorem block_1877 : block 1877 = true := by decide +kernel
private theorem block_1878 : block 1878 = true := by decide +kernel
private theorem block_1879 : block 1879 = true := by decide +kernel
private theorem block_1880 : block 1880 = true := by decide +kernel
private theorem block_1881 : block 1881 = true := by decide +kernel
private theorem block_1882 : block 1882 = true := by decide +kernel
private theorem block_1883 : block 1883 = true := by decide +kernel
private theorem block_1884 : block 1884 = true := by decide +kernel
private theorem block_1885 : block 1885 = true := by decide +kernel
private theorem block_1886 : block 1886 = true := by decide +kernel
private theorem block_1887 : block 1887 = true := by decide +kernel
private theorem block_1888 : block 1888 = true := by decide +kernel
private theorem block_1889 : block 1889 = true := by decide +kernel

theorem checked_S134 (b : ℕ) (hl : 1876 ≤ b) (hh : b < 1890) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1876 ∨ b = 1877 ∨ b = 1878 ∨ b = 1879 ∨ b = 1880 ∨ b = 1881 ∨ b = 1882 ∨ b = 1883 ∨ b = 1884 ∨ b = 1885 ∨ b = 1886 ∨ b = 1887 ∨ b = 1888 ∨ b = 1889 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1876
  · exact block_1877
  · exact block_1878
  · exact block_1879
  · exact block_1880
  · exact block_1881
  · exact block_1882
  · exact block_1883
  · exact block_1884
  · exact block_1885
  · exact block_1886
  · exact block_1887
  · exact block_1888
  · exact block_1889

end BFAsymptotic.ExactNode.CachedNode22
