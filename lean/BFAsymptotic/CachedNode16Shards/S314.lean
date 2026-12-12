import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2826 : block 2826 = true := by decide +kernel
private theorem block_2827 : block 2827 = true := by decide +kernel
private theorem block_2828 : block 2828 = true := by decide +kernel
private theorem block_2829 : block 2829 = true := by decide +kernel
private theorem block_2830 : block 2830 = true := by decide +kernel
private theorem block_2831 : block 2831 = true := by decide +kernel
private theorem block_2832 : block 2832 = true := by decide +kernel
private theorem block_2833 : block 2833 = true := by decide +kernel
private theorem block_2834 : block 2834 = true := by decide +kernel

theorem checked_S314 (b : ℕ) (hl : 2826 ≤ b) (hh : b < 2835) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2826 ∨ b = 2827 ∨ b = 2828 ∨ b = 2829 ∨ b = 2830 ∨ b = 2831 ∨ b = 2832 ∨ b = 2833 ∨ b = 2834 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2826
  · exact block_2827
  · exact block_2828
  · exact block_2829
  · exact block_2830
  · exact block_2831
  · exact block_2832
  · exact block_2833
  · exact block_2834

end BFAsymptotic.ExactNode.CachedNode16
