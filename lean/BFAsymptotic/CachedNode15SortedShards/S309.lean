import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2163 : block 2163 = true := by decide +kernel
private theorem block_2164 : block 2164 = true := by decide +kernel
private theorem block_2165 : block 2165 = true := by decide +kernel
private theorem block_2166 : block 2166 = true := by decide +kernel
private theorem block_2167 : block 2167 = true := by decide +kernel
private theorem block_2168 : block 2168 = true := by decide +kernel
private theorem block_2169 : block 2169 = true := by decide +kernel

theorem checked_S309 (b : ℕ) (hl : 2163 ≤ b) (hh : b < 2170) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2163 ∨ b = 2164 ∨ b = 2165 ∨ b = 2166 ∨ b = 2167 ∨ b = 2168 ∨ b = 2169 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2163
  · exact block_2164
  · exact block_2165
  · exact block_2166
  · exact block_2167
  · exact block_2168
  · exact block_2169

end BFAsymptotic.ExactNode.CachedNode15Sorted
