import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4634 : block 4634 = true := by decide +kernel
private theorem block_4635 : block 4635 = true := by decide +kernel
private theorem block_4636 : block 4636 = true := by decide +kernel
private theorem block_4637 : block 4637 = true := by decide +kernel
private theorem block_4638 : block 4638 = true := by decide +kernel
private theorem block_4639 : block 4639 = true := by decide +kernel
private theorem block_4640 : block 4640 = true := by decide +kernel
private theorem block_4641 : block 4641 = true := by decide +kernel
private theorem block_4642 : block 4642 = true := by decide +kernel
private theorem block_4643 : block 4643 = true := by decide +kernel
private theorem block_4644 : block 4644 = true := by decide +kernel
private theorem block_4645 : block 4645 = true := by decide +kernel
private theorem block_4646 : block 4646 = true := by decide +kernel
private theorem block_4647 : block 4647 = true := by decide +kernel

theorem checked_S331 (b : ℕ) (hl : 4634 ≤ b) (hh : b < 4648) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4634 ∨ b = 4635 ∨ b = 4636 ∨ b = 4637 ∨ b = 4638 ∨ b = 4639 ∨ b = 4640 ∨ b = 4641 ∨ b = 4642 ∨ b = 4643 ∨ b = 4644 ∨ b = 4645 ∨ b = 4646 ∨ b = 4647 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4634
  · exact block_4635
  · exact block_4636
  · exact block_4637
  · exact block_4638
  · exact block_4639
  · exact block_4640
  · exact block_4641
  · exact block_4642
  · exact block_4643
  · exact block_4644
  · exact block_4645
  · exact block_4646
  · exact block_4647

end BFAsymptotic.ExactNode.CachedNode22
