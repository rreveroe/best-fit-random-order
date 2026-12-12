import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3164 : block 3164 = true := by decide +kernel
private theorem block_3165 : block 3165 = true := by decide +kernel
private theorem block_3166 : block 3166 = true := by decide +kernel
private theorem block_3167 : block 3167 = true := by decide +kernel
private theorem block_3168 : block 3168 = true := by decide +kernel
private theorem block_3169 : block 3169 = true := by decide +kernel
private theorem block_3170 : block 3170 = true := by decide +kernel

theorem checked_S452 (b : ℕ) (hl : 3164 ≤ b) (hh : b < 3171) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3164 ∨ b = 3165 ∨ b = 3166 ∨ b = 3167 ∨ b = 3168 ∨ b = 3169 ∨ b = 3170 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3164
  · exact block_3165
  · exact block_3166
  · exact block_3167
  · exact block_3168
  · exact block_3169
  · exact block_3170

end BFAsymptotic.ExactNode.CachedNode15Sorted
