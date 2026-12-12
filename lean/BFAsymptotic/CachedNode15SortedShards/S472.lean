import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3304 : block 3304 = true := by decide +kernel
private theorem block_3305 : block 3305 = true := by decide +kernel
private theorem block_3306 : block 3306 = true := by decide +kernel
private theorem block_3307 : block 3307 = true := by decide +kernel
private theorem block_3308 : block 3308 = true := by decide +kernel
private theorem block_3309 : block 3309 = true := by decide +kernel
private theorem block_3310 : block 3310 = true := by decide +kernel

theorem checked_S472 (b : ℕ) (hl : 3304 ≤ b) (hh : b < 3311) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3304 ∨ b = 3305 ∨ b = 3306 ∨ b = 3307 ∨ b = 3308 ∨ b = 3309 ∨ b = 3310 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3304
  · exact block_3305
  · exact block_3306
  · exact block_3307
  · exact block_3308
  · exact block_3309
  · exact block_3310

end BFAsymptotic.ExactNode.CachedNode15Sorted
