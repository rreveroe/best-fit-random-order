import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1962 : block 1962 = true := by decide +kernel
private theorem block_1963 : block 1963 = true := by decide +kernel
private theorem block_1964 : block 1964 = true := by decide +kernel
private theorem block_1965 : block 1965 = true := by decide +kernel
private theorem block_1966 : block 1966 = true := by decide +kernel
private theorem block_1967 : block 1967 = true := by decide +kernel
private theorem block_1968 : block 1968 = true := by decide +kernel
private theorem block_1969 : block 1969 = true := by decide +kernel
private theorem block_1970 : block 1970 = true := by decide +kernel

theorem checked_S218 (b : ℕ) (hl : 1962 ≤ b) (hh : b < 1971) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 1962 ∨ b = 1963 ∨ b = 1964 ∨ b = 1965 ∨ b = 1966 ∨ b = 1967 ∨ b = 1968 ∨ b = 1969 ∨ b = 1970 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1962
  · exact block_1963
  · exact block_1964
  · exact block_1965
  · exact block_1966
  · exact block_1967
  · exact block_1968
  · exact block_1969
  · exact block_1970

end BFAsymptotic.ExactNode.CachedNode16
