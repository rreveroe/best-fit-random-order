import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2310 : block 2310 = true := by decide +kernel
private theorem block_2311 : block 2311 = true := by decide +kernel
private theorem block_2312 : block 2312 = true := by decide +kernel
private theorem block_2313 : block 2313 = true := by decide +kernel
private theorem block_2314 : block 2314 = true := by decide +kernel
private theorem block_2315 : block 2315 = true := by decide +kernel
private theorem block_2316 : block 2316 = true := by decide +kernel

theorem checked_S330 (b : ℕ) (hl : 2310 ≤ b) (hh : b < 2317) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2310 ∨ b = 2311 ∨ b = 2312 ∨ b = 2313 ∨ b = 2314 ∨ b = 2315 ∨ b = 2316 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2310
  · exact block_2311
  · exact block_2312
  · exact block_2313
  · exact block_2314
  · exact block_2315
  · exact block_2316

end BFAsymptotic.ExactNode.CachedNode15Sorted
