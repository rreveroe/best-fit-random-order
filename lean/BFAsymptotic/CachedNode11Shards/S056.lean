import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_560 : block 560 = true := by decide +kernel
private theorem block_561 : block 561 = true := by decide +kernel
private theorem block_562 : block 562 = true := by decide +kernel
private theorem block_563 : block 563 = true := by decide +kernel
private theorem block_564 : block 564 = true := by decide +kernel
private theorem block_565 : block 565 = true := by decide +kernel
private theorem block_566 : block 566 = true := by decide +kernel
private theorem block_567 : block 567 = true := by decide +kernel
private theorem block_568 : block 568 = true := by decide +kernel
private theorem block_569 : block 569 = true := by decide +kernel

theorem checked_S056 (b : ℕ) (hl : 560 ≤ b) (hh : b < 570) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 560 ∨ b = 561 ∨ b = 562 ∨ b = 563 ∨ b = 564 ∨ b = 565 ∨ b = 566 ∨ b = 567 ∨ b = 568 ∨ b = 569 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_560
  · exact block_561
  · exact block_562
  · exact block_563
  · exact block_564
  · exact block_565
  · exact block_566
  · exact block_567
  · exact block_568
  · exact block_569

end BFAsymptotic.ExactNode.CachedNode11
