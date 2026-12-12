import BFAsymptotic.CachedNode18Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode18
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6286 : block 6286 = true := by decide +kernel
private theorem block_6287 : block 6287 = true := by decide +kernel
private theorem block_6288 : block 6288 = true := by decide +kernel
private theorem block_6289 : block 6289 = true := by decide +kernel

theorem checked_S449 (b : ℕ) (hl : 6286 ≤ b) (hh : b < 6300) : b < 6290 → block b = true := by
  intro hfinite
  have h : b = 6286 ∨ b = 6287 ∨ b = 6288 ∨ b = 6289 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact block_6286
  · exact block_6287
  · exact block_6288
  · exact block_6289

end BFAsymptotic.ExactNode.CachedNode18
