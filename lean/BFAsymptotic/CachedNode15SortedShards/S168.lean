import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1176 : block 1176 = true := by decide +kernel
private theorem block_1177 : block 1177 = true := by decide +kernel
private theorem block_1178 : block 1178 = true := by decide +kernel
private theorem block_1179 : block 1179 = true := by decide +kernel
private theorem block_1180 : block 1180 = true := by decide +kernel
private theorem block_1181 : block 1181 = true := by decide +kernel
private theorem block_1182 : block 1182 = true := by decide +kernel

theorem checked_S168 (b : ℕ) (hl : 1176 ≤ b) (hh : b < 1183) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1176 ∨ b = 1177 ∨ b = 1178 ∨ b = 1179 ∨ b = 1180 ∨ b = 1181 ∨ b = 1182 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1176
  · exact block_1177
  · exact block_1178
  · exact block_1179
  · exact block_1180
  · exact block_1181
  · exact block_1182

end BFAsymptotic.ExactNode.CachedNode15Sorted
