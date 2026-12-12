import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5810 : block 5810 = true := by decide +kernel
private theorem block_5811 : block 5811 = true := by decide +kernel
private theorem block_5812 : block 5812 = true := by decide +kernel
private theorem block_5813 : block 5813 = true := by decide +kernel
private theorem block_5814 : block 5814 = true := by decide +kernel
private theorem block_5815 : block 5815 = true := by decide +kernel
private theorem block_5816 : block 5816 = true := by decide +kernel
private theorem block_5817 : block 5817 = true := by decide +kernel
private theorem block_5818 : block 5818 = true := by decide +kernel
private theorem block_5819 : block 5819 = true := by decide +kernel
private theorem block_5820 : block 5820 = true := by decide +kernel
private theorem block_5821 : block 5821 = true := by decide +kernel
private theorem block_5822 : block 5822 = true := by decide +kernel
private theorem block_5823 : block 5823 = true := by decide +kernel

theorem checked_S415 (b : ℕ) (hl : 5810 ≤ b) (hh : b < 5824) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5810 ∨ b = 5811 ∨ b = 5812 ∨ b = 5813 ∨ b = 5814 ∨ b = 5815 ∨ b = 5816 ∨ b = 5817 ∨ b = 5818 ∨ b = 5819 ∨ b = 5820 ∨ b = 5821 ∨ b = 5822 ∨ b = 5823 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5810
  · exact block_5811
  · exact block_5812
  · exact block_5813
  · exact block_5814
  · exact block_5815
  · exact block_5816
  · exact block_5817
  · exact block_5818
  · exact block_5819
  · exact block_5820
  · exact block_5821
  · exact block_5822
  · exact block_5823

end BFAsymptotic.ExactNode.CachedNode22
