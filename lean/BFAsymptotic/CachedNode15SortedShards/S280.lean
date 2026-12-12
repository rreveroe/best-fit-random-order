import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1960 : block 1960 = true := by decide +kernel
private theorem block_1961 : block 1961 = true := by decide +kernel
private theorem block_1962 : block 1962 = true := by decide +kernel
private theorem block_1963 : block 1963 = true := by decide +kernel
private theorem block_1964 : block 1964 = true := by decide +kernel
private theorem block_1965 : block 1965 = true := by decide +kernel
private theorem block_1966 : block 1966 = true := by decide +kernel

theorem checked_S280 (b : ℕ) (hl : 1960 ≤ b) (hh : b < 1967) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1960 ∨ b = 1961 ∨ b = 1962 ∨ b = 1963 ∨ b = 1964 ∨ b = 1965 ∨ b = 1966 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1960
  · exact block_1961
  · exact block_1962
  · exact block_1963
  · exact block_1964
  · exact block_1965
  · exact block_1966

end BFAsymptotic.ExactNode.CachedNode15Sorted
