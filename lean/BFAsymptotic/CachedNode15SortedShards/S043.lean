import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_301 : block 301 = true := by decide +kernel
private theorem block_302 : block 302 = true := by decide +kernel
private theorem block_303 : block 303 = true := by decide +kernel
private theorem block_304 : block 304 = true := by decide +kernel
private theorem block_305 : block 305 = true := by decide +kernel
private theorem block_306 : block 306 = true := by decide +kernel
private theorem block_307 : block 307 = true := by decide +kernel

theorem checked_S043 (b : ℕ) (hl : 301 ≤ b) (hh : b < 308) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 301 ∨ b = 302 ∨ b = 303 ∨ b = 304 ∨ b = 305 ∨ b = 306 ∨ b = 307 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_301
  · exact block_302
  · exact block_303
  · exact block_304
  · exact block_305
  · exact block_306
  · exact block_307

end BFAsymptotic.ExactNode.CachedNode15Sorted
