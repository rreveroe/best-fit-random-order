import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1872 : block 1872 = true := by decide +kernel
private theorem block_1873 : block 1873 = true := by decide +kernel
private theorem block_1874 : block 1874 = true := by decide +kernel
private theorem block_1875 : block 1875 = true := by decide +kernel
private theorem block_1876 : block 1876 = true := by decide +kernel
private theorem block_1877 : block 1877 = true := by decide +kernel
private theorem block_1878 : block 1878 = true := by decide +kernel
private theorem block_1879 : block 1879 = true := by decide +kernel
private theorem block_1880 : block 1880 = true := by decide +kernel

theorem checked_S208 (b : ℕ) (hl : 1872 ≤ b) (hh : b < 1881) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1872 ∨ b = 1873 ∨ b = 1874 ∨ b = 1875 ∨ b = 1876 ∨ b = 1877 ∨ b = 1878 ∨ b = 1879 ∨ b = 1880 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1872
  · exact block_1873
  · exact block_1874
  · exact block_1875
  · exact block_1876
  · exact block_1877
  · exact block_1878
  · exact block_1879
  · exact block_1880

end BFAsymptotic.ExactNode.CachedNode16
