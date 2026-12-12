import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_1197 : block 1197 = true := by decide +kernel
private theorem block_1198 : block 1198 = true := by decide +kernel
private theorem block_1199 : block 1199 = true := by decide +kernel
private theorem block_1200 : block 1200 = true := by decide +kernel
private theorem block_1201 : block 1201 = true := by decide +kernel
private theorem block_1202 : block 1202 = true := by decide +kernel
private theorem block_1203 : block 1203 = true := by decide +kernel

theorem checked_S171 (b : ℕ) (hl : 1197 ≤ b) (hh : b < 1204) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 1197 ∨ b = 1198 ∨ b = 1199 ∨ b = 1200 ∨ b = 1201 ∨ b = 1202 ∨ b = 1203 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_1197
  · exact block_1198
  · exact block_1199
  · exact block_1200
  · exact block_1201
  · exact block_1202
  · exact block_1203

end BFAsymptotic.ExactNode.CachedNode15Sorted
