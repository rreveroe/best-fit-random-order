import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8932 : block 8932 = true := by decide +kernel
private theorem block_8933 : block 8933 = true := by decide +kernel
private theorem block_8934 : block 8934 = true := by decide +kernel
private theorem block_8935 : block 8935 = true := by decide +kernel
private theorem block_8936 : block 8936 = true := by decide +kernel
private theorem block_8937 : block 8937 = true := by decide +kernel
private theorem block_8938 : block 8938 = true := by decide +kernel
private theorem block_8939 : block 8939 = true := by decide +kernel
private theorem block_8940 : block 8940 = true := by decide +kernel
private theorem block_8941 : block 8941 = true := by decide +kernel
private theorem block_8942 : block 8942 = true := by decide +kernel
private theorem block_8943 : block 8943 = true := by decide +kernel
private theorem block_8944 : block 8944 = true := by decide +kernel
private theorem block_8945 : block 8945 = true := by decide +kernel

theorem checked_S638 (b : ℕ) (hl : 8932 ≤ b) (hh : b < 8946) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8932 ∨ b = 8933 ∨ b = 8934 ∨ b = 8935 ∨ b = 8936 ∨ b = 8937 ∨ b = 8938 ∨ b = 8939 ∨ b = 8940 ∨ b = 8941 ∨ b = 8942 ∨ b = 8943 ∨ b = 8944 ∨ b = 8945 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8932
  · exact block_8933
  · exact block_8934
  · exact block_8935
  · exact block_8936
  · exact block_8937
  · exact block_8938
  · exact block_8939
  · exact block_8940
  · exact block_8941
  · exact block_8942
  · exact block_8943
  · exact block_8944
  · exact block_8945

end BFAsymptotic.ExactNode.CachedNode22
