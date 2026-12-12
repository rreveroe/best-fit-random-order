import BFAsymptotic.CachedNode17Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode17
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5306 : block 5306 = true := by decide +kernel
private theorem block_5307 : block 5307 = true := by decide +kernel
private theorem block_5308 : block 5308 = true := by decide +kernel
private theorem block_5309 : block 5309 = true := by decide +kernel
private theorem block_5310 : block 5310 = true := by decide +kernel

theorem checked_S379 (b : ℕ) (hl : 5306 ≤ b) (hh : b < 5320) : b < 5311 → block b = true := by
  intro hfinite
  have h : b = 5306 ∨ b = 5307 ∨ b = 5308 ∨ b = 5309 ∨ b = 5310 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact block_5306
  · exact block_5307
  · exact block_5308
  · exact block_5309
  · exact block_5310

end BFAsymptotic.ExactNode.CachedNode17
