import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1862 : block 1862 = true := by decide +kernel
private theorem block_1863 : block 1863 = true := by decide +kernel
private theorem block_1864 : block 1864 = true := by decide +kernel
private theorem block_1865 : block 1865 = true := by decide +kernel
private theorem block_1866 : block 1866 = true := by decide +kernel
private theorem block_1867 : block 1867 = true := by decide +kernel
private theorem block_1868 : block 1868 = true := by decide +kernel
private theorem block_1869 : block 1869 = true := by decide +kernel
private theorem block_1870 : block 1870 = true := by decide +kernel
private theorem block_1871 : block 1871 = true := by decide +kernel
private theorem block_1872 : block 1872 = true := by decide +kernel
private theorem block_1873 : block 1873 = true := by decide +kernel
private theorem block_1874 : block 1874 = true := by decide +kernel
private theorem block_1875 : block 1875 = true := by decide +kernel

theorem checked_S133 (b : ℕ) (hl : 1862 ≤ b) (hh : b < 1876) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 1862 ∨ b = 1863 ∨ b = 1864 ∨ b = 1865 ∨ b = 1866 ∨ b = 1867 ∨ b = 1868 ∨ b = 1869 ∨ b = 1870 ∨ b = 1871 ∨ b = 1872 ∨ b = 1873 ∨ b = 1874 ∨ b = 1875 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1862
  · exact block_1863
  · exact block_1864
  · exact block_1865
  · exact block_1866
  · exact block_1867
  · exact block_1868
  · exact block_1869
  · exact block_1870
  · exact block_1871
  · exact block_1872
  · exact block_1873
  · exact block_1874
  · exact block_1875

end BFAsymptotic.ExactNode.CachedNode22
