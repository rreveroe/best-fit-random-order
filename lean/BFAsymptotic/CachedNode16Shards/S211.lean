import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1899 : block 1899 = true := by decide +kernel
private theorem block_1900 : block 1900 = true := by decide +kernel
private theorem block_1901 : block 1901 = true := by decide +kernel
private theorem block_1902 : block 1902 = true := by decide +kernel
private theorem block_1903 : block 1903 = true := by decide +kernel
private theorem block_1904 : block 1904 = true := by decide +kernel
private theorem block_1905 : block 1905 = true := by decide +kernel
private theorem block_1906 : block 1906 = true := by decide +kernel
private theorem block_1907 : block 1907 = true := by decide +kernel

theorem checked_S211 (b : ℕ) (hl : 1899 ≤ b) (hh : b < 1908) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1899 ∨ b = 1900 ∨ b = 1901 ∨ b = 1902 ∨ b = 1903 ∨ b = 1904 ∨ b = 1905 ∨ b = 1906 ∨ b = 1907 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1899
  · exact block_1900
  · exact block_1901
  · exact block_1902
  · exact block_1903
  · exact block_1904
  · exact block_1905
  · exact block_1906
  · exact block_1907

end BFAsymptotic.ExactNode.CachedNode16
