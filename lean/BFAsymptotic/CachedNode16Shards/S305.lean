import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2745 : block 2745 = true := by decide +kernel
private theorem block_2746 : block 2746 = true := by decide +kernel
private theorem block_2747 : block 2747 = true := by decide +kernel
private theorem block_2748 : block 2748 = true := by decide +kernel
private theorem block_2749 : block 2749 = true := by decide +kernel
private theorem block_2750 : block 2750 = true := by decide +kernel
private theorem block_2751 : block 2751 = true := by decide +kernel
private theorem block_2752 : block 2752 = true := by decide +kernel
private theorem block_2753 : block 2753 = true := by decide +kernel

theorem checked_S305 (b : ℕ) (hl : 2745 ≤ b) (hh : b < 2754) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2745 ∨ b = 2746 ∨ b = 2747 ∨ b = 2748 ∨ b = 2749 ∨ b = 2750 ∨ b = 2751 ∨ b = 2752 ∨ b = 2753 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2745
  · exact block_2746
  · exact block_2747
  · exact block_2748
  · exact block_2749
  · exact block_2750
  · exact block_2751
  · exact block_2752
  · exact block_2753

end BFAsymptotic.ExactNode.CachedNode16
