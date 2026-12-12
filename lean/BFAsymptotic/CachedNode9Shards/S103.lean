import BFAsymptotic.CachedNode9Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode9
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_824 : block 824 = true := by decide +kernel
private theorem block_825 : block 825 = true := by decide +kernel

theorem checked_S103 (b : ℕ) (hl : 824 ≤ b) (hh : b < 832) : b < 826 → block b = true := by
  intro hfinite
  have h : b = 824 ∨ b = 825 := by omega
  rcases h with rfl | rfl
  · exact block_824
  · exact block_825

end BFAsymptotic.ExactNode.CachedNode9
