import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8456 : block 8456 = true := by decide +kernel
private theorem block_8457 : block 8457 = true := by decide +kernel
private theorem block_8458 : block 8458 = true := by decide +kernel
private theorem block_8459 : block 8459 = true := by decide +kernel
private theorem block_8460 : block 8460 = true := by decide +kernel
private theorem block_8461 : block 8461 = true := by decide +kernel
private theorem block_8462 : block 8462 = true := by decide +kernel
private theorem block_8463 : block 8463 = true := by decide +kernel
private theorem block_8464 : block 8464 = true := by decide +kernel
private theorem block_8465 : block 8465 = true := by decide +kernel
private theorem block_8466 : block 8466 = true := by decide +kernel
private theorem block_8467 : block 8467 = true := by decide +kernel
private theorem block_8468 : block 8468 = true := by decide +kernel
private theorem block_8469 : block 8469 = true := by decide +kernel

theorem checked_S604 (b : ℕ) (hl : 8456 ≤ b) (hh : b < 8470) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8456 ∨ b = 8457 ∨ b = 8458 ∨ b = 8459 ∨ b = 8460 ∨ b = 8461 ∨ b = 8462 ∨ b = 8463 ∨ b = 8464 ∨ b = 8465 ∨ b = 8466 ∨ b = 8467 ∨ b = 8468 ∨ b = 8469 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8456
  · exact block_8457
  · exact block_8458
  · exact block_8459
  · exact block_8460
  · exact block_8461
  · exact block_8462
  · exact block_8463
  · exact block_8464
  · exact block_8465
  · exact block_8466
  · exact block_8467
  · exact block_8468
  · exact block_8469

end BFAsymptotic.ExactNode.CachedNode22
