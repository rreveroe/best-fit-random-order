import BFAsymptotic.CachedNode19Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode19
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7378 : block 7378 = true := by decide +kernel
private theorem block_7379 : block 7379 = true := by decide +kernel
private theorem block_7380 : block 7380 = true := by decide +kernel
private theorem block_7381 : block 7381 = true := by decide +kernel
private theorem block_7382 : block 7382 = true := by decide +kernel

theorem checked_S527 (b : ℕ) (hl : 7378 ≤ b) (hh : b < 7392) : b < 7383 → block b = true := by
  intro hfinite
  have h : b = 7378 ∨ b = 7379 ∨ b = 7380 ∨ b = 7381 ∨ b = 7382 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact block_7378
  · exact block_7379
  · exact block_7380
  · exact block_7381
  · exact block_7382

end BFAsymptotic.ExactNode.CachedNode19
