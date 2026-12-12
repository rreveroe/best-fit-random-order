import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2088 : block 2088 = true := by decide +kernel
private theorem block_2089 : block 2089 = true := by decide +kernel
private theorem block_2090 : block 2090 = true := by decide +kernel
private theorem block_2091 : block 2091 = true := by decide +kernel
private theorem block_2092 : block 2092 = true := by decide +kernel
private theorem block_2093 : block 2093 = true := by decide +kernel
private theorem block_2094 : block 2094 = true := by decide +kernel
private theorem block_2095 : block 2095 = true := by decide +kernel
private theorem block_2096 : block 2096 = true := by decide +kernel

theorem checked_S232 (b : ℕ) (hl : 2088 ≤ b) (hh : b < 2097) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2088 ∨ b = 2089 ∨ b = 2090 ∨ b = 2091 ∨ b = 2092 ∨ b = 2093 ∨ b = 2094 ∨ b = 2095 ∨ b = 2096 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2088
  · exact block_2089
  · exact block_2090
  · exact block_2091
  · exact block_2092
  · exact block_2093
  · exact block_2094
  · exact block_2095
  · exact block_2096

end BFAsymptotic.ExactNode.CachedNode16
