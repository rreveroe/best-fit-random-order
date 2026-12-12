import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_294 : block 294 = true := by decide +kernel
private theorem block_295 : block 295 = true := by decide +kernel
private theorem block_296 : block 296 = true := by decide +kernel
private theorem block_297 : block 297 = true := by decide +kernel
private theorem block_298 : block 298 = true := by decide +kernel
private theorem block_299 : block 299 = true := by decide +kernel
private theorem block_300 : block 300 = true := by decide +kernel

theorem checked_S042 (b : ℕ) (hl : 294 ≤ b) (hh : b < 301) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 294 ∨ b = 295 ∨ b = 296 ∨ b = 297 ∨ b = 298 ∨ b = 299 ∨ b = 300 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_294
  · exact block_295
  · exact block_296
  · exact block_297
  · exact block_298
  · exact block_299
  · exact block_300

end BFAsymptotic.ExactNode.CachedNode15Sorted
