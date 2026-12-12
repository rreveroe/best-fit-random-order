import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1141 : block 1141 = true := by decide +kernel
private theorem block_1142 : block 1142 = true := by decide +kernel
private theorem block_1143 : block 1143 = true := by decide +kernel
private theorem block_1144 : block 1144 = true := by decide +kernel
private theorem block_1145 : block 1145 = true := by decide +kernel
private theorem block_1146 : block 1146 = true := by decide +kernel
private theorem block_1147 : block 1147 = true := by decide +kernel

theorem checked_S163 (b : ℕ) (hl : 1141 ≤ b) (hh : b < 1148) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1141 ∨ b = 1142 ∨ b = 1143 ∨ b = 1144 ∨ b = 1145 ∨ b = 1146 ∨ b = 1147 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1141
  · exact block_1142
  · exact block_1143
  · exact block_1144
  · exact block_1145
  · exact block_1146
  · exact block_1147

end BFAsymptotic.ExactNode.CachedNode15Sorted
