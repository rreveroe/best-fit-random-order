import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2674 : block 2674 = true := by decide +kernel
private theorem block_2675 : block 2675 = true := by decide +kernel
private theorem block_2676 : block 2676 = true := by decide +kernel
private theorem block_2677 : block 2677 = true := by decide +kernel
private theorem block_2678 : block 2678 = true := by decide +kernel
private theorem block_2679 : block 2679 = true := by decide +kernel
private theorem block_2680 : block 2680 = true := by decide +kernel
private theorem block_2681 : block 2681 = true := by decide +kernel
private theorem block_2682 : block 2682 = true := by decide +kernel
private theorem block_2683 : block 2683 = true := by decide +kernel
private theorem block_2684 : block 2684 = true := by decide +kernel
private theorem block_2685 : block 2685 = true := by decide +kernel
private theorem block_2686 : block 2686 = true := by decide +kernel
private theorem block_2687 : block 2687 = true := by decide +kernel

theorem checked_S191 (b : ℕ) (hl : 2674 ≤ b) (hh : b < 2688) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2674 ∨ b = 2675 ∨ b = 2676 ∨ b = 2677 ∨ b = 2678 ∨ b = 2679 ∨ b = 2680 ∨ b = 2681 ∨ b = 2682 ∨ b = 2683 ∨ b = 2684 ∨ b = 2685 ∨ b = 2686 ∨ b = 2687 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2674
  · exact block_2675
  · exact block_2676
  · exact block_2677
  · exact block_2678
  · exact block_2679
  · exact block_2680
  · exact block_2681
  · exact block_2682
  · exact block_2683
  · exact block_2684
  · exact block_2685
  · exact block_2686
  · exact block_2687

end BFAsymptotic.ExactNode.CachedNode22
