import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5558 : block 5558 = true := by decide +kernel
private theorem block_5559 : block 5559 = true := by decide +kernel
private theorem block_5560 : block 5560 = true := by decide +kernel
private theorem block_5561 : block 5561 = true := by decide +kernel
private theorem block_5562 : block 5562 = true := by decide +kernel
private theorem block_5563 : block 5563 = true := by decide +kernel
private theorem block_5564 : block 5564 = true := by decide +kernel
private theorem block_5565 : block 5565 = true := by decide +kernel
private theorem block_5566 : block 5566 = true := by decide +kernel
private theorem block_5567 : block 5567 = true := by decide +kernel
private theorem block_5568 : block 5568 = true := by decide +kernel
private theorem block_5569 : block 5569 = true := by decide +kernel
private theorem block_5570 : block 5570 = true := by decide +kernel
private theorem block_5571 : block 5571 = true := by decide +kernel

theorem checked_S397 (b : ℕ) (hl : 5558 ≤ b) (hh : b < 5572) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5558 ∨ b = 5559 ∨ b = 5560 ∨ b = 5561 ∨ b = 5562 ∨ b = 5563 ∨ b = 5564 ∨ b = 5565 ∨ b = 5566 ∨ b = 5567 ∨ b = 5568 ∨ b = 5569 ∨ b = 5570 ∨ b = 5571 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5558
  · exact block_5559
  · exact block_5560
  · exact block_5561
  · exact block_5562
  · exact block_5563
  · exact block_5564
  · exact block_5565
  · exact block_5566
  · exact block_5567
  · exact block_5568
  · exact block_5569
  · exact block_5570
  · exact block_5571

end BFAsymptotic.ExactNode.CachedNode22
