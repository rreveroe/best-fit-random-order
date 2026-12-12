import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7560 : block 7560 = true := by decide +kernel
private theorem block_7561 : block 7561 = true := by decide +kernel
private theorem block_7562 : block 7562 = true := by decide +kernel
private theorem block_7563 : block 7563 = true := by decide +kernel
private theorem block_7564 : block 7564 = true := by decide +kernel
private theorem block_7565 : block 7565 = true := by decide +kernel
private theorem block_7566 : block 7566 = true := by decide +kernel
private theorem block_7567 : block 7567 = true := by decide +kernel
private theorem block_7568 : block 7568 = true := by decide +kernel
private theorem block_7569 : block 7569 = true := by decide +kernel
private theorem block_7570 : block 7570 = true := by decide +kernel
private theorem block_7571 : block 7571 = true := by decide +kernel
private theorem block_7572 : block 7572 = true := by decide +kernel
private theorem block_7573 : block 7573 = true := by decide +kernel

theorem checked_S540 (b : ℕ) (hl : 7560 ≤ b) (hh : b < 7574) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7560 ∨ b = 7561 ∨ b = 7562 ∨ b = 7563 ∨ b = 7564 ∨ b = 7565 ∨ b = 7566 ∨ b = 7567 ∨ b = 7568 ∨ b = 7569 ∨ b = 7570 ∨ b = 7571 ∨ b = 7572 ∨ b = 7573 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7560
  · exact block_7561
  · exact block_7562
  · exact block_7563
  · exact block_7564
  · exact block_7565
  · exact block_7566
  · exact block_7567
  · exact block_7568
  · exact block_7569
  · exact block_7570
  · exact block_7571
  · exact block_7572
  · exact block_7573

end BFAsymptotic.ExactNode.CachedNode22
