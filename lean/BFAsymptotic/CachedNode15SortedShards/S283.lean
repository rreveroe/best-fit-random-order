import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1981 : block 1981 = true := by decide +kernel
private theorem block_1982 : block 1982 = true := by decide +kernel
private theorem block_1983 : block 1983 = true := by decide +kernel
private theorem block_1984 : block 1984 = true := by decide +kernel
private theorem block_1985 : block 1985 = true := by decide +kernel
private theorem block_1986 : block 1986 = true := by decide +kernel
private theorem block_1987 : block 1987 = true := by decide +kernel

theorem checked_S283 (b : ℕ) (hl : 1981 ≤ b) (hh : b < 1988) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1981 ∨ b = 1982 ∨ b = 1983 ∨ b = 1984 ∨ b = 1985 ∨ b = 1986 ∨ b = 1987 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1981
  · exact block_1982
  · exact block_1983
  · exact block_1984
  · exact block_1985
  · exact block_1986
  · exact block_1987

end BFAsymptotic.ExactNode.CachedNode15Sorted
