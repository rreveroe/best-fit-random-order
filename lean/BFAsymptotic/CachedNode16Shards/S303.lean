import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2727 : block 2727 = true := by decide +kernel
private theorem block_2728 : block 2728 = true := by decide +kernel
private theorem block_2729 : block 2729 = true := by decide +kernel
private theorem block_2730 : block 2730 = true := by decide +kernel
private theorem block_2731 : block 2731 = true := by decide +kernel
private theorem block_2732 : block 2732 = true := by decide +kernel
private theorem block_2733 : block 2733 = true := by decide +kernel
private theorem block_2734 : block 2734 = true := by decide +kernel
private theorem block_2735 : block 2735 = true := by decide +kernel

theorem checked_S303 (b : ℕ) (hl : 2727 ≤ b) (hh : b < 2736) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2727 ∨ b = 2728 ∨ b = 2729 ∨ b = 2730 ∨ b = 2731 ∨ b = 2732 ∨ b = 2733 ∨ b = 2734 ∨ b = 2735 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2727
  · exact block_2728
  · exact block_2729
  · exact block_2730
  · exact block_2731
  · exact block_2732
  · exact block_2733
  · exact block_2734
  · exact block_2735

end BFAsymptotic.ExactNode.CachedNode16
