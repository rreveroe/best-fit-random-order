import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2736 : block 2736 = true := by decide +kernel
private theorem block_2737 : block 2737 = true := by decide +kernel
private theorem block_2738 : block 2738 = true := by decide +kernel
private theorem block_2739 : block 2739 = true := by decide +kernel
private theorem block_2740 : block 2740 = true := by decide +kernel
private theorem block_2741 : block 2741 = true := by decide +kernel
private theorem block_2742 : block 2742 = true := by decide +kernel
private theorem block_2743 : block 2743 = true := by decide +kernel
private theorem block_2744 : block 2744 = true := by decide +kernel

theorem checked_S304 (b : ℕ) (hl : 2736 ≤ b) (hh : b < 2745) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2736 ∨ b = 2737 ∨ b = 2738 ∨ b = 2739 ∨ b = 2740 ∨ b = 2741 ∨ b = 2742 ∨ b = 2743 ∨ b = 2744 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2736
  · exact block_2737
  · exact block_2738
  · exact block_2739
  · exact block_2740
  · exact block_2741
  · exact block_2742
  · exact block_2743
  · exact block_2744

end BFAsymptotic.ExactNode.CachedNode16
