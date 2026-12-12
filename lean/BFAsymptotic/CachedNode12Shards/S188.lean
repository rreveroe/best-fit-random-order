import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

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

theorem checked_S188 (b : ℕ) (hl : 1880 ≤ b) (hh : b < 1890) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1880 ∨ b = 1881 ∨ b = 1882 ∨ b = 1883 ∨ b = 1884 ∨ b = 1885 ∨ b = 1886 ∨ b = 1887 ∨ b = 1888 ∨ b = 1889 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end BFAsymptotic.ExactNode.CachedNode12
