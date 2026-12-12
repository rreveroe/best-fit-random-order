import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8876 : block 8876 = true := by decide +kernel
private theorem block_8877 : block 8877 = true := by decide +kernel
private theorem block_8878 : block 8878 = true := by decide +kernel
private theorem block_8879 : block 8879 = true := by decide +kernel
private theorem block_8880 : block 8880 = true := by decide +kernel
private theorem block_8881 : block 8881 = true := by decide +kernel
private theorem block_8882 : block 8882 = true := by decide +kernel
private theorem block_8883 : block 8883 = true := by decide +kernel
private theorem block_8884 : block 8884 = true := by decide +kernel
private theorem block_8885 : block 8885 = true := by decide +kernel
private theorem block_8886 : block 8886 = true := by decide +kernel
private theorem block_8887 : block 8887 = true := by decide +kernel
private theorem block_8888 : block 8888 = true := by decide +kernel
private theorem block_8889 : block 8889 = true := by decide +kernel

theorem checked_S634 (b : ℕ) (hl : 8876 ≤ b) (hh : b < 8890) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8876 ∨ b = 8877 ∨ b = 8878 ∨ b = 8879 ∨ b = 8880 ∨ b = 8881 ∨ b = 8882 ∨ b = 8883 ∨ b = 8884 ∨ b = 8885 ∨ b = 8886 ∨ b = 8887 ∨ b = 8888 ∨ b = 8889 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8876
  · exact block_8877
  · exact block_8878
  · exact block_8879
  · exact block_8880
  · exact block_8881
  · exact block_8882
  · exact block_8883
  · exact block_8884
  · exact block_8885
  · exact block_8886
  · exact block_8887
  · exact block_8888
  · exact block_8889

end BFAsymptotic.ExactNode.CachedNode22
