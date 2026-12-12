import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2835 : block 2835 = true := by decide +kernel
private theorem block_2836 : block 2836 = true := by decide +kernel
private theorem block_2837 : block 2837 = true := by decide +kernel
private theorem block_2838 : block 2838 = true := by decide +kernel
private theorem block_2839 : block 2839 = true := by decide +kernel
private theorem block_2840 : block 2840 = true := by decide +kernel
private theorem block_2841 : block 2841 = true := by decide +kernel

theorem checked_S405 (b : ℕ) (hl : 2835 ≤ b) (hh : b < 2842) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 2835 ∨ b = 2836 ∨ b = 2837 ∨ b = 2838 ∨ b = 2839 ∨ b = 2840 ∨ b = 2841 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2835
  · exact block_2836
  · exact block_2837
  · exact block_2838
  · exact block_2839
  · exact block_2840
  · exact block_2841

end BFAsymptotic.ExactNode.CachedNode15Sorted
