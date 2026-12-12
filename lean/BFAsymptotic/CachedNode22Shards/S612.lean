import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8568 : block 8568 = true := by decide +kernel
private theorem block_8569 : block 8569 = true := by decide +kernel
private theorem block_8570 : block 8570 = true := by decide +kernel
private theorem block_8571 : block 8571 = true := by decide +kernel
private theorem block_8572 : block 8572 = true := by decide +kernel
private theorem block_8573 : block 8573 = true := by decide +kernel
private theorem block_8574 : block 8574 = true := by decide +kernel
private theorem block_8575 : block 8575 = true := by decide +kernel
private theorem block_8576 : block 8576 = true := by decide +kernel
private theorem block_8577 : block 8577 = true := by decide +kernel
private theorem block_8578 : block 8578 = true := by decide +kernel
private theorem block_8579 : block 8579 = true := by decide +kernel
private theorem block_8580 : block 8580 = true := by decide +kernel
private theorem block_8581 : block 8581 = true := by decide +kernel

theorem checked_S612 (b : ℕ) (hl : 8568 ≤ b) (hh : b < 8582) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8568 ∨ b = 8569 ∨ b = 8570 ∨ b = 8571 ∨ b = 8572 ∨ b = 8573 ∨ b = 8574 ∨ b = 8575 ∨ b = 8576 ∨ b = 8577 ∨ b = 8578 ∨ b = 8579 ∨ b = 8580 ∨ b = 8581 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8568
  · exact block_8569
  · exact block_8570
  · exact block_8571
  · exact block_8572
  · exact block_8573
  · exact block_8574
  · exact block_8575
  · exact block_8576
  · exact block_8577
  · exact block_8578
  · exact block_8579
  · exact block_8580
  · exact block_8581

end BFAsymptotic.ExactNode.CachedNode22
