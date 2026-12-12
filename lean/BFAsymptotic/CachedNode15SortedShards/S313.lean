import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2191 : block 2191 = true := by decide +kernel
private theorem block_2192 : block 2192 = true := by decide +kernel
private theorem block_2193 : block 2193 = true := by decide +kernel
private theorem block_2194 : block 2194 = true := by decide +kernel
private theorem block_2195 : block 2195 = true := by decide +kernel
private theorem block_2196 : block 2196 = true := by decide +kernel
private theorem block_2197 : block 2197 = true := by decide +kernel

theorem checked_S313 (b : ℕ) (hl : 2191 ≤ b) (hh : b < 2198) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2191 ∨ b = 2192 ∨ b = 2193 ∨ b = 2194 ∨ b = 2195 ∨ b = 2196 ∨ b = 2197 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2191
  · exact block_2192
  · exact block_2193
  · exact block_2194
  · exact block_2195
  · exact block_2196
  · exact block_2197

end BFAsymptotic.ExactNode.CachedNode15Sorted
