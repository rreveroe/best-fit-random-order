import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2065 : block 2065 = true := by decide +kernel
private theorem block_2066 : block 2066 = true := by decide +kernel
private theorem block_2067 : block 2067 = true := by decide +kernel
private theorem block_2068 : block 2068 = true := by decide +kernel
private theorem block_2069 : block 2069 = true := by decide +kernel
private theorem block_2070 : block 2070 = true := by decide +kernel
private theorem block_2071 : block 2071 = true := by decide +kernel

theorem checked_S295 (b : ℕ) (hl : 2065 ≤ b) (hh : b < 2072) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2065 ∨ b = 2066 ∨ b = 2067 ∨ b = 2068 ∨ b = 2069 ∨ b = 2070 ∨ b = 2071 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2065
  · exact block_2066
  · exact block_2067
  · exact block_2068
  · exact block_2069
  · exact block_2070
  · exact block_2071

end BFAsymptotic.ExactNode.CachedNode15Sorted
