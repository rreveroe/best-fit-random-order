import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3325 : block 3325 = true := by decide +kernel
private theorem block_3326 : block 3326 = true := by decide +kernel
private theorem block_3327 : block 3327 = true := by decide +kernel
private theorem block_3328 : block 3328 = true := by decide +kernel
private theorem block_3329 : block 3329 = true := by decide +kernel
private theorem block_3330 : block 3330 = true := by decide +kernel
private theorem block_3331 : block 3331 = true := by decide +kernel

theorem checked_S475 (b : ℕ) (hl : 3325 ≤ b) (hh : b < 3332) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3325 ∨ b = 3326 ∨ b = 3327 ∨ b = 3328 ∨ b = 3329 ∨ b = 3330 ∨ b = 3331 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3325
  · exact block_3326
  · exact block_3327
  · exact block_3328
  · exact block_3329
  · exact block_3330
  · exact block_3331

end BFAsymptotic.ExactNode.CachedNode15Sorted
