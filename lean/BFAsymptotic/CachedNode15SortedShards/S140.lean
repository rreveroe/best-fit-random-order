import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_980 : block 980 = true := by decide +kernel
private theorem block_981 : block 981 = true := by decide +kernel
private theorem block_982 : block 982 = true := by decide +kernel
private theorem block_983 : block 983 = true := by decide +kernel
private theorem block_984 : block 984 = true := by decide +kernel
private theorem block_985 : block 985 = true := by decide +kernel
private theorem block_986 : block 986 = true := by decide +kernel

theorem checked_S140 (b : ℕ) (hl : 980 ≤ b) (hh : b < 987) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 980 ∨ b = 981 ∨ b = 982 ∨ b = 983 ∨ b = 984 ∨ b = 985 ∨ b = 986 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_980
  · exact block_981
  · exact block_982
  · exact block_983
  · exact block_984
  · exact block_985
  · exact block_986

end BFAsymptotic.ExactNode.CachedNode15Sorted
