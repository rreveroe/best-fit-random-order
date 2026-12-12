import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2718 : block 2718 = true := by decide +kernel
private theorem block_2719 : block 2719 = true := by decide +kernel
private theorem block_2720 : block 2720 = true := by decide +kernel
private theorem block_2721 : block 2721 = true := by decide +kernel
private theorem block_2722 : block 2722 = true := by decide +kernel
private theorem block_2723 : block 2723 = true := by decide +kernel
private theorem block_2724 : block 2724 = true := by decide +kernel
private theorem block_2725 : block 2725 = true := by decide +kernel
private theorem block_2726 : block 2726 = true := by decide +kernel

theorem checked_S302 (b : ℕ) (hl : 2718 ≤ b) (hh : b < 2727) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2718 ∨ b = 2719 ∨ b = 2720 ∨ b = 2721 ∨ b = 2722 ∨ b = 2723 ∨ b = 2724 ∨ b = 2725 ∨ b = 2726 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2718
  · exact block_2719
  · exact block_2720
  · exact block_2721
  · exact block_2722
  · exact block_2723
  · exact block_2724
  · exact block_2725
  · exact block_2726

end BFAsymptotic.ExactNode.CachedNode16
