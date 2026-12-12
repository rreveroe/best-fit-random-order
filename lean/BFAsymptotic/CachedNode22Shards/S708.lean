import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9912 : block 9912 = true := by decide +kernel
private theorem block_9913 : block 9913 = true := by decide +kernel
private theorem block_9914 : block 9914 = true := by decide +kernel
private theorem block_9915 : block 9915 = true := by decide +kernel
private theorem block_9916 : block 9916 = true := by decide +kernel
private theorem block_9917 : block 9917 = true := by decide +kernel
private theorem block_9918 : block 9918 = true := by decide +kernel
private theorem block_9919 : block 9919 = true := by decide +kernel
private theorem block_9920 : block 9920 = true := by decide +kernel
private theorem block_9921 : block 9921 = true := by decide +kernel
private theorem block_9922 : block 9922 = true := by decide +kernel
private theorem block_9923 : block 9923 = true := by decide +kernel
private theorem block_9924 : block 9924 = true := by decide +kernel
private theorem block_9925 : block 9925 = true := by decide +kernel

theorem checked_S708 (b : ℕ) (hl : 9912 ≤ b) (hh : b < 9926) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9912 ∨ b = 9913 ∨ b = 9914 ∨ b = 9915 ∨ b = 9916 ∨ b = 9917 ∨ b = 9918 ∨ b = 9919 ∨ b = 9920 ∨ b = 9921 ∨ b = 9922 ∨ b = 9923 ∨ b = 9924 ∨ b = 9925 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9912
  · exact block_9913
  · exact block_9914
  · exact block_9915
  · exact block_9916
  · exact block_9917
  · exact block_9918
  · exact block_9919
  · exact block_9920
  · exact block_9921
  · exact block_9922
  · exact block_9923
  · exact block_9924
  · exact block_9925

end BFAsymptotic.ExactNode.CachedNode22
