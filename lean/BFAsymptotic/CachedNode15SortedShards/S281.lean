import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1967 : block 1967 = true := by decide +kernel
private theorem block_1968 : block 1968 = true := by decide +kernel
private theorem block_1969 : block 1969 = true := by decide +kernel
private theorem block_1970 : block 1970 = true := by decide +kernel
private theorem block_1971 : block 1971 = true := by decide +kernel
private theorem block_1972 : block 1972 = true := by decide +kernel
private theorem block_1973 : block 1973 = true := by decide +kernel

theorem checked_S281 (b : ℕ) (hl : 1967 ≤ b) (hh : b < 1974) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1967 ∨ b = 1968 ∨ b = 1969 ∨ b = 1970 ∨ b = 1971 ∨ b = 1972 ∨ b = 1973 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1967
  · exact block_1968
  · exact block_1969
  · exact block_1970
  · exact block_1971
  · exact block_1972
  · exact block_1973

end BFAsymptotic.ExactNode.CachedNode15Sorted
