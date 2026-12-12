import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2828 : block 2828 = true := by decide +kernel
private theorem block_2829 : block 2829 = true := by decide +kernel
private theorem block_2830 : block 2830 = true := by decide +kernel
private theorem block_2831 : block 2831 = true := by decide +kernel
private theorem block_2832 : block 2832 = true := by decide +kernel
private theorem block_2833 : block 2833 = true := by decide +kernel
private theorem block_2834 : block 2834 = true := by decide +kernel
private theorem block_2835 : block 2835 = true := by decide +kernel
private theorem block_2836 : block 2836 = true := by decide +kernel
private theorem block_2837 : block 2837 = true := by decide +kernel
private theorem block_2838 : block 2838 = true := by decide +kernel
private theorem block_2839 : block 2839 = true := by decide +kernel
private theorem block_2840 : block 2840 = true := by decide +kernel
private theorem block_2841 : block 2841 = true := by decide +kernel

theorem checked_S202 (b : ℕ) (hl : 2828 ≤ b) (hh : b < 2842) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2828 ∨ b = 2829 ∨ b = 2830 ∨ b = 2831 ∨ b = 2832 ∨ b = 2833 ∨ b = 2834 ∨ b = 2835 ∨ b = 2836 ∨ b = 2837 ∨ b = 2838 ∨ b = 2839 ∨ b = 2840 ∨ b = 2841 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2828
  · exact block_2829
  · exact block_2830
  · exact block_2831
  · exact block_2832
  · exact block_2833
  · exact block_2834
  · exact block_2835
  · exact block_2836
  · exact block_2837
  · exact block_2838
  · exact block_2839
  · exact block_2840
  · exact block_2841

end BFAsymptotic.ExactNode.CachedNode22
