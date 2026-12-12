import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3006 : block 3006 = true := by decide +kernel
private theorem block_3007 : block 3007 = true := by decide +kernel
private theorem block_3008 : block 3008 = true := by decide +kernel
private theorem block_3009 : block 3009 = true := by decide +kernel
private theorem block_3010 : block 3010 = true := by decide +kernel
private theorem block_3011 : block 3011 = true := by decide +kernel
private theorem block_3012 : block 3012 = true := by decide +kernel
private theorem block_3013 : block 3013 = true := by decide +kernel
private theorem block_3014 : block 3014 = true := by decide +kernel

theorem checked_S334 (b : ℕ) (hl : 3006 ≤ b) (hh : b < 3015) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3006 ∨ b = 3007 ∨ b = 3008 ∨ b = 3009 ∨ b = 3010 ∨ b = 3011 ∨ b = 3012 ∨ b = 3013 ∨ b = 3014 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3006
  · exact block_3007
  · exact block_3008
  · exact block_3009
  · exact block_3010
  · exact block_3011
  · exact block_3012
  · exact block_3013
  · exact block_3014

end BFAsymptotic.ExactNode.CachedNode16
