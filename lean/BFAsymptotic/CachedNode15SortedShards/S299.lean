import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2093 : block 2093 = true := by decide +kernel
private theorem block_2094 : block 2094 = true := by decide +kernel
private theorem block_2095 : block 2095 = true := by decide +kernel
private theorem block_2096 : block 2096 = true := by decide +kernel
private theorem block_2097 : block 2097 = true := by decide +kernel
private theorem block_2098 : block 2098 = true := by decide +kernel
private theorem block_2099 : block 2099 = true := by decide +kernel

theorem checked_S299 (b : ℕ) (hl : 2093 ≤ b) (hh : b < 2100) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2093 ∨ b = 2094 ∨ b = 2095 ∨ b = 2096 ∨ b = 2097 ∨ b = 2098 ∨ b = 2099 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2093
  · exact block_2094
  · exact block_2095
  · exact block_2096
  · exact block_2097
  · exact block_2098
  · exact block_2099

end BFAsymptotic.ExactNode.CachedNode15Sorted
