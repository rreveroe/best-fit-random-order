import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9828 : block 9828 = true := by decide +kernel
private theorem block_9829 : block 9829 = true := by decide +kernel
private theorem block_9830 : block 9830 = true := by decide +kernel
private theorem block_9831 : block 9831 = true := by decide +kernel
private theorem block_9832 : block 9832 = true := by decide +kernel
private theorem block_9833 : block 9833 = true := by decide +kernel
private theorem block_9834 : block 9834 = true := by decide +kernel
private theorem block_9835 : block 9835 = true := by decide +kernel
private theorem block_9836 : block 9836 = true := by decide +kernel
private theorem block_9837 : block 9837 = true := by decide +kernel
private theorem block_9838 : block 9838 = true := by decide +kernel
private theorem block_9839 : block 9839 = true := by decide +kernel
private theorem block_9840 : block 9840 = true := by decide +kernel
private theorem block_9841 : block 9841 = true := by decide +kernel

theorem checked_S702 (b : ℕ) (hl : 9828 ≤ b) (hh : b < 9842) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9828 ∨ b = 9829 ∨ b = 9830 ∨ b = 9831 ∨ b = 9832 ∨ b = 9833 ∨ b = 9834 ∨ b = 9835 ∨ b = 9836 ∨ b = 9837 ∨ b = 9838 ∨ b = 9839 ∨ b = 9840 ∨ b = 9841 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9828
  · exact block_9829
  · exact block_9830
  · exact block_9831
  · exact block_9832
  · exact block_9833
  · exact block_9834
  · exact block_9835
  · exact block_9836
  · exact block_9837
  · exact block_9838
  · exact block_9839
  · exact block_9840
  · exact block_9841

end BFAsymptotic.ExactNode.CachedNode22
