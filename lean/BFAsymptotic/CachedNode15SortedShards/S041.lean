import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_287 : block 287 = true := by decide +kernel
private theorem block_288 : block 288 = true := by decide +kernel
private theorem block_289 : block 289 = true := by decide +kernel
private theorem block_290 : block 290 = true := by decide +kernel
private theorem block_291 : block 291 = true := by decide +kernel
private theorem block_292 : block 292 = true := by decide +kernel
private theorem block_293 : block 293 = true := by decide +kernel

theorem checked_S041 (b : ℕ) (hl : 287 ≤ b) (hh : b < 294) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 287 ∨ b = 288 ∨ b = 289 ∨ b = 290 ∨ b = 291 ∨ b = 292 ∨ b = 293 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_287
  · exact block_288
  · exact block_289
  · exact block_290
  · exact block_291
  · exact block_292
  · exact block_293

end BFAsymptotic.ExactNode.CachedNode15Sorted
