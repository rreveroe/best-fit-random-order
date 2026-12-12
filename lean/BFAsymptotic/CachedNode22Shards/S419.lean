import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5866 : block 5866 = true := by decide +kernel
private theorem block_5867 : block 5867 = true := by decide +kernel
private theorem block_5868 : block 5868 = true := by decide +kernel
private theorem block_5869 : block 5869 = true := by decide +kernel
private theorem block_5870 : block 5870 = true := by decide +kernel
private theorem block_5871 : block 5871 = true := by decide +kernel
private theorem block_5872 : block 5872 = true := by decide +kernel
private theorem block_5873 : block 5873 = true := by decide +kernel
private theorem block_5874 : block 5874 = true := by decide +kernel
private theorem block_5875 : block 5875 = true := by decide +kernel
private theorem block_5876 : block 5876 = true := by decide +kernel
private theorem block_5877 : block 5877 = true := by decide +kernel
private theorem block_5878 : block 5878 = true := by decide +kernel
private theorem block_5879 : block 5879 = true := by decide +kernel

theorem checked_S419 (b : ℕ) (hl : 5866 ≤ b) (hh : b < 5880) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5866 ∨ b = 5867 ∨ b = 5868 ∨ b = 5869 ∨ b = 5870 ∨ b = 5871 ∨ b = 5872 ∨ b = 5873 ∨ b = 5874 ∨ b = 5875 ∨ b = 5876 ∨ b = 5877 ∨ b = 5878 ∨ b = 5879 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5866
  · exact block_5867
  · exact block_5868
  · exact block_5869
  · exact block_5870
  · exact block_5871
  · exact block_5872
  · exact block_5873
  · exact block_5874
  · exact block_5875
  · exact block_5876
  · exact block_5877
  · exact block_5878
  · exact block_5879

end BFAsymptotic.ExactNode.CachedNode22
