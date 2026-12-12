import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2772 : block 2772 = true := by decide +kernel
private theorem block_2773 : block 2773 = true := by decide +kernel
private theorem block_2774 : block 2774 = true := by decide +kernel
private theorem block_2775 : block 2775 = true := by decide +kernel
private theorem block_2776 : block 2776 = true := by decide +kernel
private theorem block_2777 : block 2777 = true := by decide +kernel
private theorem block_2778 : block 2778 = true := by decide +kernel
private theorem block_2779 : block 2779 = true := by decide +kernel
private theorem block_2780 : block 2780 = true := by decide +kernel
private theorem block_2781 : block 2781 = true := by decide +kernel
private theorem block_2782 : block 2782 = true := by decide +kernel
private theorem block_2783 : block 2783 = true := by decide +kernel
private theorem block_2784 : block 2784 = true := by decide +kernel
private theorem block_2785 : block 2785 = true := by decide +kernel

theorem checked_S198 (b : ℕ) (hl : 2772 ≤ b) (hh : b < 2786) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2772 ∨ b = 2773 ∨ b = 2774 ∨ b = 2775 ∨ b = 2776 ∨ b = 2777 ∨ b = 2778 ∨ b = 2779 ∨ b = 2780 ∨ b = 2781 ∨ b = 2782 ∨ b = 2783 ∨ b = 2784 ∨ b = 2785 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2772
  · exact block_2773
  · exact block_2774
  · exact block_2775
  · exact block_2776
  · exact block_2777
  · exact block_2778
  · exact block_2779
  · exact block_2780
  · exact block_2781
  · exact block_2782
  · exact block_2783
  · exact block_2784
  · exact block_2785

end BFAsymptotic.ExactNode.CachedNode22
