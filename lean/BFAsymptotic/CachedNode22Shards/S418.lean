import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5852 : block 5852 = true := by decide +kernel
private theorem block_5853 : block 5853 = true := by decide +kernel
private theorem block_5854 : block 5854 = true := by decide +kernel
private theorem block_5855 : block 5855 = true := by decide +kernel
private theorem block_5856 : block 5856 = true := by decide +kernel
private theorem block_5857 : block 5857 = true := by decide +kernel
private theorem block_5858 : block 5858 = true := by decide +kernel
private theorem block_5859 : block 5859 = true := by decide +kernel
private theorem block_5860 : block 5860 = true := by decide +kernel
private theorem block_5861 : block 5861 = true := by decide +kernel
private theorem block_5862 : block 5862 = true := by decide +kernel
private theorem block_5863 : block 5863 = true := by decide +kernel
private theorem block_5864 : block 5864 = true := by decide +kernel
private theorem block_5865 : block 5865 = true := by decide +kernel

theorem checked_S418 (b : ℕ) (hl : 5852 ≤ b) (hh : b < 5866) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5852 ∨ b = 5853 ∨ b = 5854 ∨ b = 5855 ∨ b = 5856 ∨ b = 5857 ∨ b = 5858 ∨ b = 5859 ∨ b = 5860 ∨ b = 5861 ∨ b = 5862 ∨ b = 5863 ∨ b = 5864 ∨ b = 5865 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5852
  · exact block_5853
  · exact block_5854
  · exact block_5855
  · exact block_5856
  · exact block_5857
  · exact block_5858
  · exact block_5859
  · exact block_5860
  · exact block_5861
  · exact block_5862
  · exact block_5863
  · exact block_5864
  · exact block_5865

end BFAsymptotic.ExactNode.CachedNode22
