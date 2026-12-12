import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5544 : block 5544 = true := by decide +kernel
private theorem block_5545 : block 5545 = true := by decide +kernel
private theorem block_5546 : block 5546 = true := by decide +kernel
private theorem block_5547 : block 5547 = true := by decide +kernel
private theorem block_5548 : block 5548 = true := by decide +kernel
private theorem block_5549 : block 5549 = true := by decide +kernel
private theorem block_5550 : block 5550 = true := by decide +kernel
private theorem block_5551 : block 5551 = true := by decide +kernel
private theorem block_5552 : block 5552 = true := by decide +kernel
private theorem block_5553 : block 5553 = true := by decide +kernel
private theorem block_5554 : block 5554 = true := by decide +kernel
private theorem block_5555 : block 5555 = true := by decide +kernel
private theorem block_5556 : block 5556 = true := by decide +kernel
private theorem block_5557 : block 5557 = true := by decide +kernel

theorem checked_S396 (b : ℕ) (hl : 5544 ≤ b) (hh : b < 5558) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5544 ∨ b = 5545 ∨ b = 5546 ∨ b = 5547 ∨ b = 5548 ∨ b = 5549 ∨ b = 5550 ∨ b = 5551 ∨ b = 5552 ∨ b = 5553 ∨ b = 5554 ∨ b = 5555 ∨ b = 5556 ∨ b = 5557 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5544
  · exact block_5545
  · exact block_5546
  · exact block_5547
  · exact block_5548
  · exact block_5549
  · exact block_5550
  · exact block_5551
  · exact block_5552
  · exact block_5553
  · exact block_5554
  · exact block_5555
  · exact block_5556
  · exact block_5557

end BFAsymptotic.ExactNode.CachedNode22
