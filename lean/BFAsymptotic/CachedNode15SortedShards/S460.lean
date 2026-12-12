import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3220 : block 3220 = true := by decide +kernel
private theorem block_3221 : block 3221 = true := by decide +kernel
private theorem block_3222 : block 3222 = true := by decide +kernel
private theorem block_3223 : block 3223 = true := by decide +kernel
private theorem block_3224 : block 3224 = true := by decide +kernel
private theorem block_3225 : block 3225 = true := by decide +kernel
private theorem block_3226 : block 3226 = true := by decide +kernel

theorem checked_S460 (b : ℕ) (hl : 3220 ≤ b) (hh : b < 3227) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3220 ∨ b = 3221 ∨ b = 3222 ∨ b = 3223 ∨ b = 3224 ∨ b = 3225 ∨ b = 3226 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3220
  · exact block_3221
  · exact block_3222
  · exact block_3223
  · exact block_3224
  · exact block_3225
  · exact block_3226

end BFAsymptotic.ExactNode.CachedNode15Sorted
