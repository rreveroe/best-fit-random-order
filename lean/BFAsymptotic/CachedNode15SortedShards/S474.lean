import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3318 : block 3318 = true := by decide +kernel
private theorem block_3319 : block 3319 = true := by decide +kernel
private theorem block_3320 : block 3320 = true := by decide +kernel
private theorem block_3321 : block 3321 = true := by decide +kernel
private theorem block_3322 : block 3322 = true := by decide +kernel
private theorem block_3323 : block 3323 = true := by decide +kernel
private theorem block_3324 : block 3324 = true := by decide +kernel

theorem checked_S474 (b : ℕ) (hl : 3318 ≤ b) (hh : b < 3325) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3318 ∨ b = 3319 ∨ b = 3320 ∨ b = 3321 ∨ b = 3322 ∨ b = 3323 ∨ b = 3324 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3318
  · exact block_3319
  · exact block_3320
  · exact block_3321
  · exact block_3322
  · exact block_3323
  · exact block_3324

end BFAsymptotic.ExactNode.CachedNode15Sorted
