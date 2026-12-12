import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9772 : block 9772 = true := by decide +kernel
private theorem block_9773 : block 9773 = true := by decide +kernel
private theorem block_9774 : block 9774 = true := by decide +kernel
private theorem block_9775 : block 9775 = true := by decide +kernel
private theorem block_9776 : block 9776 = true := by decide +kernel
private theorem block_9777 : block 9777 = true := by decide +kernel
private theorem block_9778 : block 9778 = true := by decide +kernel
private theorem block_9779 : block 9779 = true := by decide +kernel
private theorem block_9780 : block 9780 = true := by decide +kernel
private theorem block_9781 : block 9781 = true := by decide +kernel
private theorem block_9782 : block 9782 = true := by decide +kernel
private theorem block_9783 : block 9783 = true := by decide +kernel
private theorem block_9784 : block 9784 = true := by decide +kernel
private theorem block_9785 : block 9785 = true := by decide +kernel

theorem checked_S698 (b : ℕ) (hl : 9772 ≤ b) (hh : b < 9786) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9772 ∨ b = 9773 ∨ b = 9774 ∨ b = 9775 ∨ b = 9776 ∨ b = 9777 ∨ b = 9778 ∨ b = 9779 ∨ b = 9780 ∨ b = 9781 ∨ b = 9782 ∨ b = 9783 ∨ b = 9784 ∨ b = 9785 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9772
  · exact block_9773
  · exact block_9774
  · exact block_9775
  · exact block_9776
  · exact block_9777
  · exact block_9778
  · exact block_9779
  · exact block_9780
  · exact block_9781
  · exact block_9782
  · exact block_9783
  · exact block_9784
  · exact block_9785

end BFAsymptotic.ExactNode.CachedNode22
