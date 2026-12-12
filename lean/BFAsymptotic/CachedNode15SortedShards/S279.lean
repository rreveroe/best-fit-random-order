import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1953 : block 1953 = true := by decide +kernel
private theorem block_1954 : block 1954 = true := by decide +kernel
private theorem block_1955 : block 1955 = true := by decide +kernel
private theorem block_1956 : block 1956 = true := by decide +kernel
private theorem block_1957 : block 1957 = true := by decide +kernel
private theorem block_1958 : block 1958 = true := by decide +kernel
private theorem block_1959 : block 1959 = true := by decide +kernel

theorem checked_S279 (b : ℕ) (hl : 1953 ≤ b) (hh : b < 1960) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1953 ∨ b = 1954 ∨ b = 1955 ∨ b = 1956 ∨ b = 1957 ∨ b = 1958 ∨ b = 1959 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1953
  · exact block_1954
  · exact block_1955
  · exact block_1956
  · exact block_1957
  · exact block_1958
  · exact block_1959

end BFAsymptotic.ExactNode.CachedNode15Sorted
