import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2086 : block 2086 = true := by decide +kernel
private theorem block_2087 : block 2087 = true := by decide +kernel
private theorem block_2088 : block 2088 = true := by decide +kernel
private theorem block_2089 : block 2089 = true := by decide +kernel
private theorem block_2090 : block 2090 = true := by decide +kernel
private theorem block_2091 : block 2091 = true := by decide +kernel
private theorem block_2092 : block 2092 = true := by decide +kernel

theorem checked_S298 (b : ℕ) (hl : 2086 ≤ b) (hh : b < 2093) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2086 ∨ b = 2087 ∨ b = 2088 ∨ b = 2089 ∨ b = 2090 ∨ b = 2091 ∨ b = 2092 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2086
  · exact block_2087
  · exact block_2088
  · exact block_2089
  · exact block_2090
  · exact block_2091
  · exact block_2092

end BFAsymptotic.ExactNode.CachedNode15Sorted
