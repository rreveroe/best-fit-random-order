import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5628 : block 5628 = true := by decide +kernel
private theorem block_5629 : block 5629 = true := by decide +kernel
private theorem block_5630 : block 5630 = true := by decide +kernel
private theorem block_5631 : block 5631 = true := by decide +kernel
private theorem block_5632 : block 5632 = true := by decide +kernel
private theorem block_5633 : block 5633 = true := by decide +kernel
private theorem block_5634 : block 5634 = true := by decide +kernel
private theorem block_5635 : block 5635 = true := by decide +kernel
private theorem block_5636 : block 5636 = true := by decide +kernel
private theorem block_5637 : block 5637 = true := by decide +kernel
private theorem block_5638 : block 5638 = true := by decide +kernel
private theorem block_5639 : block 5639 = true := by decide +kernel
private theorem block_5640 : block 5640 = true := by decide +kernel
private theorem block_5641 : block 5641 = true := by decide +kernel

theorem checked_S402 (b : ℕ) (hl : 5628 ≤ b) (hh : b < 5642) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5628 ∨ b = 5629 ∨ b = 5630 ∨ b = 5631 ∨ b = 5632 ∨ b = 5633 ∨ b = 5634 ∨ b = 5635 ∨ b = 5636 ∨ b = 5637 ∨ b = 5638 ∨ b = 5639 ∨ b = 5640 ∨ b = 5641 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5628
  · exact block_5629
  · exact block_5630
  · exact block_5631
  · exact block_5632
  · exact block_5633
  · exact block_5634
  · exact block_5635
  · exact block_5636
  · exact block_5637
  · exact block_5638
  · exact block_5639
  · exact block_5640
  · exact block_5641

end BFAsymptotic.ExactNode.CachedNode22
