import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2061 : block 2061 = true := by decide +kernel
private theorem block_2062 : block 2062 = true := by decide +kernel
private theorem block_2063 : block 2063 = true := by decide +kernel
private theorem block_2064 : block 2064 = true := by decide +kernel
private theorem block_2065 : block 2065 = true := by decide +kernel
private theorem block_2066 : block 2066 = true := by decide +kernel
private theorem block_2067 : block 2067 = true := by decide +kernel
private theorem block_2068 : block 2068 = true := by decide +kernel
private theorem block_2069 : block 2069 = true := by decide +kernel

theorem checked_S229 (b : ℕ) (hl : 2061 ≤ b) (hh : b < 2070) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2061 ∨ b = 2062 ∨ b = 2063 ∨ b = 2064 ∨ b = 2065 ∨ b = 2066 ∨ b = 2067 ∨ b = 2068 ∨ b = 2069 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2061
  · exact block_2062
  · exact block_2063
  · exact block_2064
  · exact block_2065
  · exact block_2066
  · exact block_2067
  · exact block_2068
  · exact block_2069

end BFAsymptotic.ExactNode.CachedNode16
