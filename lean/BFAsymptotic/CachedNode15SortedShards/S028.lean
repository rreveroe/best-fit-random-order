import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_196 : block 196 = true := by decide +kernel
private theorem block_197 : block 197 = true := by decide +kernel
private theorem block_198 : block 198 = true := by decide +kernel
private theorem block_199 : block 199 = true := by decide +kernel
private theorem block_200 : block 200 = true := by decide +kernel
private theorem block_201 : block 201 = true := by decide +kernel
private theorem block_202 : block 202 = true := by decide +kernel

theorem checked_S028 (b : ℕ) (hl : 196 ≤ b) (hh : b < 203) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 196 ∨ b = 197 ∨ b = 198 ∨ b = 199 ∨ b = 200 ∨ b = 201 ∨ b = 202 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_196
  · exact block_197
  · exact block_198
  · exact block_199
  · exact block_200
  · exact block_201
  · exact block_202

end BFAsymptotic.ExactNode.CachedNode15Sorted
