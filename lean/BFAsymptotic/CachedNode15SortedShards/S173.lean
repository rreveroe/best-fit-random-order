import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1211 : block 1211 = true := by decide +kernel
private theorem block_1212 : block 1212 = true := by decide +kernel
private theorem block_1213 : block 1213 = true := by decide +kernel
private theorem block_1214 : block 1214 = true := by decide +kernel
private theorem block_1215 : block 1215 = true := by decide +kernel
private theorem block_1216 : block 1216 = true := by decide +kernel
private theorem block_1217 : block 1217 = true := by decide +kernel

theorem checked_S173 (b : ℕ) (hl : 1211 ≤ b) (hh : b < 1218) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1211 ∨ b = 1212 ∨ b = 1213 ∨ b = 1214 ∨ b = 1215 ∨ b = 1216 ∨ b = 1217 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1211
  · exact block_1212
  · exact block_1213
  · exact block_1214
  · exact block_1215
  · exact block_1216
  · exact block_1217

end BFAsymptotic.ExactNode.CachedNode15Sorted
