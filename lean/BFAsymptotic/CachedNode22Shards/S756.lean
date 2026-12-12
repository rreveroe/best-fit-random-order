import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10584 : block 10584 = true := by decide +kernel
private theorem block_10585 : block 10585 = true := by decide +kernel
private theorem block_10586 : block 10586 = true := by decide +kernel
private theorem block_10587 : block 10587 = true := by decide +kernel
private theorem block_10588 : block 10588 = true := by decide +kernel
private theorem block_10589 : block 10589 = true := by decide +kernel
private theorem block_10590 : block 10590 = true := by decide +kernel
private theorem block_10591 : block 10591 = true := by decide +kernel
private theorem block_10592 : block 10592 = true := by decide +kernel
private theorem block_10593 : block 10593 = true := by decide +kernel
private theorem block_10594 : block 10594 = true := by decide +kernel
private theorem block_10595 : block 10595 = true := by decide +kernel
private theorem block_10596 : block 10596 = true := by decide +kernel
private theorem block_10597 : block 10597 = true := by decide +kernel

theorem checked_S756 (b : ℕ) (hl : 10584 ≤ b) (hh : b < 10598) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10584 ∨ b = 10585 ∨ b = 10586 ∨ b = 10587 ∨ b = 10588 ∨ b = 10589 ∨ b = 10590 ∨ b = 10591 ∨ b = 10592 ∨ b = 10593 ∨ b = 10594 ∨ b = 10595 ∨ b = 10596 ∨ b = 10597 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10584
  · exact block_10585
  · exact block_10586
  · exact block_10587
  · exact block_10588
  · exact block_10589
  · exact block_10590
  · exact block_10591
  · exact block_10592
  · exact block_10593
  · exact block_10594
  · exact block_10595
  · exact block_10596
  · exact block_10597

end BFAsymptotic.ExactNode.CachedNode22
