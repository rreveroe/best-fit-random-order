import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2730 : block 2730 = true := by decide +kernel
private theorem block_2731 : block 2731 = true := by decide +kernel
private theorem block_2732 : block 2732 = true := by decide +kernel
private theorem block_2733 : block 2733 = true := by decide +kernel
private theorem block_2734 : block 2734 = true := by decide +kernel
private theorem block_2735 : block 2735 = true := by decide +kernel
private theorem block_2736 : block 2736 = true := by decide +kernel
private theorem block_2737 : block 2737 = true := by decide +kernel
private theorem block_2738 : block 2738 = true := by decide +kernel
private theorem block_2739 : block 2739 = true := by decide +kernel
private theorem block_2740 : block 2740 = true := by decide +kernel
private theorem block_2741 : block 2741 = true := by decide +kernel
private theorem block_2742 : block 2742 = true := by decide +kernel
private theorem block_2743 : block 2743 = true := by decide +kernel

theorem checked_S195 (b : ℕ) (hl : 2730 ≤ b) (hh : b < 2744) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2730 ∨ b = 2731 ∨ b = 2732 ∨ b = 2733 ∨ b = 2734 ∨ b = 2735 ∨ b = 2736 ∨ b = 2737 ∨ b = 2738 ∨ b = 2739 ∨ b = 2740 ∨ b = 2741 ∨ b = 2742 ∨ b = 2743 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2730
  · exact block_2731
  · exact block_2732
  · exact block_2733
  · exact block_2734
  · exact block_2735
  · exact block_2736
  · exact block_2737
  · exact block_2738
  · exact block_2739
  · exact block_2740
  · exact block_2741
  · exact block_2742
  · exact block_2743

end BFAsymptotic.ExactNode.CachedNode22
