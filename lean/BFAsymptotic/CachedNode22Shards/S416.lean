import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5824 : block 5824 = true := by decide +kernel
private theorem block_5825 : block 5825 = true := by decide +kernel
private theorem block_5826 : block 5826 = true := by decide +kernel
private theorem block_5827 : block 5827 = true := by decide +kernel
private theorem block_5828 : block 5828 = true := by decide +kernel
private theorem block_5829 : block 5829 = true := by decide +kernel
private theorem block_5830 : block 5830 = true := by decide +kernel
private theorem block_5831 : block 5831 = true := by decide +kernel
private theorem block_5832 : block 5832 = true := by decide +kernel
private theorem block_5833 : block 5833 = true := by decide +kernel
private theorem block_5834 : block 5834 = true := by decide +kernel
private theorem block_5835 : block 5835 = true := by decide +kernel
private theorem block_5836 : block 5836 = true := by decide +kernel
private theorem block_5837 : block 5837 = true := by decide +kernel

theorem checked_S416 (b : ℕ) (hl : 5824 ≤ b) (hh : b < 5838) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5824 ∨ b = 5825 ∨ b = 5826 ∨ b = 5827 ∨ b = 5828 ∨ b = 5829 ∨ b = 5830 ∨ b = 5831 ∨ b = 5832 ∨ b = 5833 ∨ b = 5834 ∨ b = 5835 ∨ b = 5836 ∨ b = 5837 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5824
  · exact block_5825
  · exact block_5826
  · exact block_5827
  · exact block_5828
  · exact block_5829
  · exact block_5830
  · exact block_5831
  · exact block_5832
  · exact block_5833
  · exact block_5834
  · exact block_5835
  · exact block_5836
  · exact block_5837

end BFAsymptotic.ExactNode.CachedNode22
