import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10514 : block 10514 = true := by decide +kernel
private theorem block_10515 : block 10515 = true := by decide +kernel
private theorem block_10516 : block 10516 = true := by decide +kernel
private theorem block_10517 : block 10517 = true := by decide +kernel
private theorem block_10518 : block 10518 = true := by decide +kernel
private theorem block_10519 : block 10519 = true := by decide +kernel
private theorem block_10520 : block 10520 = true := by decide +kernel
private theorem block_10521 : block 10521 = true := by decide +kernel
private theorem block_10522 : block 10522 = true := by decide +kernel
private theorem block_10523 : block 10523 = true := by decide +kernel
private theorem block_10524 : block 10524 = true := by decide +kernel
private theorem block_10525 : block 10525 = true := by decide +kernel
private theorem block_10526 : block 10526 = true := by decide +kernel
private theorem block_10527 : block 10527 = true := by decide +kernel

theorem checked_S751 (b : ℕ) (hl : 10514 ≤ b) (hh : b < 10528) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10514 ∨ b = 10515 ∨ b = 10516 ∨ b = 10517 ∨ b = 10518 ∨ b = 10519 ∨ b = 10520 ∨ b = 10521 ∨ b = 10522 ∨ b = 10523 ∨ b = 10524 ∨ b = 10525 ∨ b = 10526 ∨ b = 10527 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10514
  · exact block_10515
  · exact block_10516
  · exact block_10517
  · exact block_10518
  · exact block_10519
  · exact block_10520
  · exact block_10521
  · exact block_10522
  · exact block_10523
  · exact block_10524
  · exact block_10525
  · exact block_10526
  · exact block_10527

end BFAsymptotic.ExactNode.CachedNode22
