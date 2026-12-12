import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1900 : block 1900 = true := by decide +kernel
private theorem block_1901 : block 1901 = true := by decide +kernel
private theorem block_1902 : block 1902 = true := by decide +kernel
private theorem block_1903 : block 1903 = true := by decide +kernel
private theorem block_1904 : block 1904 = true := by decide +kernel

theorem checked_S190 (b : ℕ) (hl : 1900 ≤ b) (hh : b < 1910) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 1900 ∨ b = 1901 ∨ b = 1902 ∨ b = 1903 ∨ b = 1904 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact block_1900
  · exact block_1901
  · exact block_1902
  · exact block_1903
  · exact block_1904

end BFAsymptotic.ExactNode.CachedNode12
