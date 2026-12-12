import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3206 : block 3206 = true := by decide +kernel
private theorem block_3207 : block 3207 = true := by decide +kernel
private theorem block_3208 : block 3208 = true := by decide +kernel
private theorem block_3209 : block 3209 = true := by decide +kernel
private theorem block_3210 : block 3210 = true := by decide +kernel
private theorem block_3211 : block 3211 = true := by decide +kernel
private theorem block_3212 : block 3212 = true := by decide +kernel

theorem checked_S458 (b : ℕ) (hl : 3206 ≤ b) (hh : b < 3213) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3206 ∨ b = 3207 ∨ b = 3208 ∨ b = 3209 ∨ b = 3210 ∨ b = 3211 ∨ b = 3212 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3206
  · exact block_3207
  · exact block_3208
  · exact block_3209
  · exact block_3210
  · exact block_3211
  · exact block_3212

end BFAsymptotic.ExactNode.CachedNode15Sorted
