import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7546 : block 7546 = true := by decide +kernel
private theorem block_7547 : block 7547 = true := by decide +kernel
private theorem block_7548 : block 7548 = true := by decide +kernel
private theorem block_7549 : block 7549 = true := by decide +kernel
private theorem block_7550 : block 7550 = true := by decide +kernel
private theorem block_7551 : block 7551 = true := by decide +kernel
private theorem block_7552 : block 7552 = true := by decide +kernel
private theorem block_7553 : block 7553 = true := by decide +kernel
private theorem block_7554 : block 7554 = true := by decide +kernel
private theorem block_7555 : block 7555 = true := by decide +kernel
private theorem block_7556 : block 7556 = true := by decide +kernel
private theorem block_7557 : block 7557 = true := by decide +kernel
private theorem block_7558 : block 7558 = true := by decide +kernel
private theorem block_7559 : block 7559 = true := by decide +kernel

theorem checked_S539 (b : ℕ) (hl : 7546 ≤ b) (hh : b < 7560) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7546 ∨ b = 7547 ∨ b = 7548 ∨ b = 7549 ∨ b = 7550 ∨ b = 7551 ∨ b = 7552 ∨ b = 7553 ∨ b = 7554 ∨ b = 7555 ∨ b = 7556 ∨ b = 7557 ∨ b = 7558 ∨ b = 7559 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7546
  · exact block_7547
  · exact block_7548
  · exact block_7549
  · exact block_7550
  · exact block_7551
  · exact block_7552
  · exact block_7553
  · exact block_7554
  · exact block_7555
  · exact block_7556
  · exact block_7557
  · exact block_7558
  · exact block_7559

end BFAsymptotic.ExactNode.CachedNode22
