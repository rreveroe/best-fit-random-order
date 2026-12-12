import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3444 : block 3444 = true := by decide +kernel
private theorem block_3445 : block 3445 = true := by decide +kernel
private theorem block_3446 : block 3446 = true := by decide +kernel
private theorem block_3447 : block 3447 = true := by decide +kernel
private theorem block_3448 : block 3448 = true := by decide +kernel
private theorem block_3449 : block 3449 = true := by decide +kernel
private theorem block_3450 : block 3450 = true := by decide +kernel

theorem checked_S492 (b : ℕ) (hl : 3444 ≤ b) (hh : b < 3451) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3444 ∨ b = 3445 ∨ b = 3446 ∨ b = 3447 ∨ b = 3448 ∨ b = 3449 ∨ b = 3450 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3444
  · exact block_3445
  · exact block_3446
  · exact block_3447
  · exact block_3448
  · exact block_3449
  · exact block_3450

end BFAsymptotic.ExactNode.CachedNode15Sorted
