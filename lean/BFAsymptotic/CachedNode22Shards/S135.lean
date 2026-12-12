import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1890 : block 1890 = true := by decide +kernel
private theorem block_1891 : block 1891 = true := by decide +kernel
private theorem block_1892 : block 1892 = true := by decide +kernel
private theorem block_1893 : block 1893 = true := by decide +kernel
private theorem block_1894 : block 1894 = true := by decide +kernel
private theorem block_1895 : block 1895 = true := by decide +kernel
private theorem block_1896 : block 1896 = true := by decide +kernel
private theorem block_1897 : block 1897 = true := by decide +kernel
private theorem block_1898 : block 1898 = true := by decide +kernel
private theorem block_1899 : block 1899 = true := by decide +kernel
private theorem block_1900 : block 1900 = true := by decide +kernel
private theorem block_1901 : block 1901 = true := by decide +kernel
private theorem block_1902 : block 1902 = true := by decide +kernel
private theorem block_1903 : block 1903 = true := by decide +kernel

theorem checked_S135 (b : ℕ) (hl : 1890 ≤ b) (hh : b < 1904) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1890 ∨ b = 1891 ∨ b = 1892 ∨ b = 1893 ∨ b = 1894 ∨ b = 1895 ∨ b = 1896 ∨ b = 1897 ∨ b = 1898 ∨ b = 1899 ∨ b = 1900 ∨ b = 1901 ∨ b = 1902 ∨ b = 1903 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1890
  · exact block_1891
  · exact block_1892
  · exact block_1893
  · exact block_1894
  · exact block_1895
  · exact block_1896
  · exact block_1897
  · exact block_1898
  · exact block_1899
  · exact block_1900
  · exact block_1901
  · exact block_1902
  · exact block_1903

end BFAsymptotic.ExactNode.CachedNode22
