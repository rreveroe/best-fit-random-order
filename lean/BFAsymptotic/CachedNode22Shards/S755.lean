import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10570 : block 10570 = true := by decide +kernel
private theorem block_10571 : block 10571 = true := by decide +kernel
private theorem block_10572 : block 10572 = true := by decide +kernel
private theorem block_10573 : block 10573 = true := by decide +kernel
private theorem block_10574 : block 10574 = true := by decide +kernel
private theorem block_10575 : block 10575 = true := by decide +kernel
private theorem block_10576 : block 10576 = true := by decide +kernel
private theorem block_10577 : block 10577 = true := by decide +kernel
private theorem block_10578 : block 10578 = true := by decide +kernel
private theorem block_10579 : block 10579 = true := by decide +kernel
private theorem block_10580 : block 10580 = true := by decide +kernel
private theorem block_10581 : block 10581 = true := by decide +kernel
private theorem block_10582 : block 10582 = true := by decide +kernel
private theorem block_10583 : block 10583 = true := by decide +kernel

theorem checked_S755 (b : ℕ) (hl : 10570 ≤ b) (hh : b < 10584) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10570 ∨ b = 10571 ∨ b = 10572 ∨ b = 10573 ∨ b = 10574 ∨ b = 10575 ∨ b = 10576 ∨ b = 10577 ∨ b = 10578 ∨ b = 10579 ∨ b = 10580 ∨ b = 10581 ∨ b = 10582 ∨ b = 10583 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10570
  · exact block_10571
  · exact block_10572
  · exact block_10573
  · exact block_10574
  · exact block_10575
  · exact block_10576
  · exact block_10577
  · exact block_10578
  · exact block_10579
  · exact block_10580
  · exact block_10581
  · exact block_10582
  · exact block_10583

end BFAsymptotic.ExactNode.CachedNode22
