import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_987 : block 987 = true := by decide +kernel
private theorem block_988 : block 988 = true := by decide +kernel
private theorem block_989 : block 989 = true := by decide +kernel
private theorem block_990 : block 990 = true := by decide +kernel
private theorem block_991 : block 991 = true := by decide +kernel
private theorem block_992 : block 992 = true := by decide +kernel
private theorem block_993 : block 993 = true := by decide +kernel

theorem checked_S141 (b : ℕ) (hl : 987 ≤ b) (hh : b < 994) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 987 ∨ b = 988 ∨ b = 989 ∨ b = 990 ∨ b = 991 ∨ b = 992 ∨ b = 993 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_987
  · exact block_988
  · exact block_989
  · exact block_990
  · exact block_991
  · exact block_992
  · exact block_993

end BFAsymptotic.ExactNode.CachedNode15Sorted
