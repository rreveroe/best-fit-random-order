import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6776 : block 6776 = true := by decide +kernel
private theorem block_6777 : block 6777 = true := by decide +kernel
private theorem block_6778 : block 6778 = true := by decide +kernel
private theorem block_6779 : block 6779 = true := by decide +kernel
private theorem block_6780 : block 6780 = true := by decide +kernel
private theorem block_6781 : block 6781 = true := by decide +kernel
private theorem block_6782 : block 6782 = true := by decide +kernel
private theorem block_6783 : block 6783 = true := by decide +kernel
private theorem block_6784 : block 6784 = true := by decide +kernel
private theorem block_6785 : block 6785 = true := by decide +kernel
private theorem block_6786 : block 6786 = true := by decide +kernel
private theorem block_6787 : block 6787 = true := by decide +kernel
private theorem block_6788 : block 6788 = true := by decide +kernel
private theorem block_6789 : block 6789 = true := by decide +kernel

theorem checked_S484 (b : ℕ) (hl : 6776 ≤ b) (hh : b < 6790) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6776 ∨ b = 6777 ∨ b = 6778 ∨ b = 6779 ∨ b = 6780 ∨ b = 6781 ∨ b = 6782 ∨ b = 6783 ∨ b = 6784 ∨ b = 6785 ∨ b = 6786 ∨ b = 6787 ∨ b = 6788 ∨ b = 6789 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6776
  · exact block_6777
  · exact block_6778
  · exact block_6779
  · exact block_6780
  · exact block_6781
  · exact block_6782
  · exact block_6783
  · exact block_6784
  · exact block_6785
  · exact block_6786
  · exact block_6787
  · exact block_6788
  · exact block_6789

end BFAsymptotic.ExactNode.CachedNode22
