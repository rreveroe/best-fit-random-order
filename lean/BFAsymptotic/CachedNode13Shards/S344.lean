import BFAsymptotic.CachedNode13Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode13
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2408 : block 2408 = true := by decide +kernel

theorem checked_S344 (b : ℕ) (hl : 2408 ≤ b) (hh : b < 2415) : b < 2409 → block b = true := by
  intro hfinite
  have h : b = 2408 := by omega
  rcases h with rfl
  · exact block_2408

end BFAsymptotic.ExactNode.CachedNode13
