import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10598 : block 10598 = true := by decide +kernel
private theorem block_10599 : block 10599 = true := by decide +kernel
private theorem block_10600 : block 10600 = true := by decide +kernel
private theorem block_10601 : block 10601 = true := by decide +kernel
private theorem block_10602 : block 10602 = true := by decide +kernel
private theorem block_10603 : block 10603 = true := by decide +kernel
private theorem block_10604 : block 10604 = true := by decide +kernel
private theorem block_10605 : block 10605 = true := by decide +kernel
private theorem block_10606 : block 10606 = true := by decide +kernel
private theorem block_10607 : block 10607 = true := by decide +kernel
private theorem block_10608 : block 10608 = true := by decide +kernel
private theorem block_10609 : block 10609 = true := by decide +kernel
private theorem block_10610 : block 10610 = true := by decide +kernel
private theorem block_10611 : block 10611 = true := by decide +kernel

theorem checked_S757 (b : ℕ) (hl : 10598 ≤ b) (hh : b < 10612) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10598 ∨ b = 10599 ∨ b = 10600 ∨ b = 10601 ∨ b = 10602 ∨ b = 10603 ∨ b = 10604 ∨ b = 10605 ∨ b = 10606 ∨ b = 10607 ∨ b = 10608 ∨ b = 10609 ∨ b = 10610 ∨ b = 10611 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10598
  · exact block_10599
  · exact block_10600
  · exact block_10601
  · exact block_10602
  · exact block_10603
  · exact block_10604
  · exact block_10605
  · exact block_10606
  · exact block_10607
  · exact block_10608
  · exact block_10609
  · exact block_10610
  · exact block_10611

end BFAsymptotic.ExactNode.CachedNode22
