import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_776 : block 776 = true := by decide +kernel
private theorem block_777 : block 777 = true := by decide +kernel
private theorem block_778 : block 778 = true := by decide +kernel
private theorem block_779 : block 779 = true := by decide +kernel
private theorem block_780 : block 780 = true := by decide +kernel
private theorem block_781 : block 781 = true := by decide +kernel
private theorem block_782 : block 782 = true := by decide +kernel
private theorem block_783 : block 783 = true := by decide +kernel

theorem checked_S097 (b : ℕ) (hl : 776 ≤ b) (hh : b < 784) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 776 ∨ b = 777 ∨ b = 778 ∨ b = 779 ∨ b = 780 ∨ b = 781 ∨ b = 782 ∨ b = 783 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_776
  · exact block_777
  · exact block_778
  · exact block_779
  · exact block_780
  · exact block_781
  · exact block_782
  · exact block_783

end BFAsymptotic.ExactNode.CachedNode10
