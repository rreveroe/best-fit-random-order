import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4437 : block 4437 = true := by decide +kernel
private theorem block_4438 : block 4438 = true := by decide +kernel
private theorem block_4439 : block 4439 = true := by decide +kernel

theorem checked_S493 (b : ℕ) (hl : 4437 ≤ b) (hh : b < 4446) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4437 ∨ b = 4438 ∨ b = 4439 := by omega
  rcases h with rfl | rfl | rfl
  · exact block_4437
  · exact block_4438
  · exact block_4439

end BFAsymptotic.ExactNode.CachedNode16
