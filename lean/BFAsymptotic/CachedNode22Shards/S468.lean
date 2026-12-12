import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6552 : block 6552 = true := by decide +kernel
private theorem block_6553 : block 6553 = true := by decide +kernel
private theorem block_6554 : block 6554 = true := by decide +kernel
private theorem block_6555 : block 6555 = true := by decide +kernel
private theorem block_6556 : block 6556 = true := by decide +kernel
private theorem block_6557 : block 6557 = true := by decide +kernel
private theorem block_6558 : block 6558 = true := by decide +kernel
private theorem block_6559 : block 6559 = true := by decide +kernel
private theorem block_6560 : block 6560 = true := by decide +kernel
private theorem block_6561 : block 6561 = true := by decide +kernel
private theorem block_6562 : block 6562 = true := by decide +kernel
private theorem block_6563 : block 6563 = true := by decide +kernel
private theorem block_6564 : block 6564 = true := by decide +kernel
private theorem block_6565 : block 6565 = true := by decide +kernel

theorem checked_S468 (b : ℕ) (hl : 6552 ≤ b) (hh : b < 6566) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6552 ∨ b = 6553 ∨ b = 6554 ∨ b = 6555 ∨ b = 6556 ∨ b = 6557 ∨ b = 6558 ∨ b = 6559 ∨ b = 6560 ∨ b = 6561 ∨ b = 6562 ∨ b = 6563 ∨ b = 6564 ∨ b = 6565 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6552
  · exact block_6553
  · exact block_6554
  · exact block_6555
  · exact block_6556
  · exact block_6557
  · exact block_6558
  · exact block_6559
  · exact block_6560
  · exact block_6561
  · exact block_6562
  · exact block_6563
  · exact block_6564
  · exact block_6565

end BFAsymptotic.ExactNode.CachedNode22
