import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2716 : block 2716 = true := by decide +kernel
private theorem block_2717 : block 2717 = true := by decide +kernel
private theorem block_2718 : block 2718 = true := by decide +kernel
private theorem block_2719 : block 2719 = true := by decide +kernel
private theorem block_2720 : block 2720 = true := by decide +kernel
private theorem block_2721 : block 2721 = true := by decide +kernel
private theorem block_2722 : block 2722 = true := by decide +kernel
private theorem block_2723 : block 2723 = true := by decide +kernel
private theorem block_2724 : block 2724 = true := by decide +kernel
private theorem block_2725 : block 2725 = true := by decide +kernel
private theorem block_2726 : block 2726 = true := by decide +kernel
private theorem block_2727 : block 2727 = true := by decide +kernel
private theorem block_2728 : block 2728 = true := by decide +kernel
private theorem block_2729 : block 2729 = true := by decide +kernel

theorem checked_S194 (b : ℕ) (hl : 2716 ≤ b) (hh : b < 2730) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2716 ∨ b = 2717 ∨ b = 2718 ∨ b = 2719 ∨ b = 2720 ∨ b = 2721 ∨ b = 2722 ∨ b = 2723 ∨ b = 2724 ∨ b = 2725 ∨ b = 2726 ∨ b = 2727 ∨ b = 2728 ∨ b = 2729 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2716
  · exact block_2717
  · exact block_2718
  · exact block_2719
  · exact block_2720
  · exact block_2721
  · exact block_2722
  · exact block_2723
  · exact block_2724
  · exact block_2725
  · exact block_2726
  · exact block_2727
  · exact block_2728
  · exact block_2729

end BFAsymptotic.ExactNode.CachedNode22
