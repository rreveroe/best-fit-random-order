import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9926 : block 9926 = true := by decide +kernel
private theorem block_9927 : block 9927 = true := by decide +kernel
private theorem block_9928 : block 9928 = true := by decide +kernel
private theorem block_9929 : block 9929 = true := by decide +kernel
private theorem block_9930 : block 9930 = true := by decide +kernel
private theorem block_9931 : block 9931 = true := by decide +kernel
private theorem block_9932 : block 9932 = true := by decide +kernel
private theorem block_9933 : block 9933 = true := by decide +kernel
private theorem block_9934 : block 9934 = true := by decide +kernel
private theorem block_9935 : block 9935 = true := by decide +kernel
private theorem block_9936 : block 9936 = true := by decide +kernel
private theorem block_9937 : block 9937 = true := by decide +kernel
private theorem block_9938 : block 9938 = true := by decide +kernel
private theorem block_9939 : block 9939 = true := by decide +kernel

theorem checked_S709 (b : ℕ) (hl : 9926 ≤ b) (hh : b < 9940) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9926 ∨ b = 9927 ∨ b = 9928 ∨ b = 9929 ∨ b = 9930 ∨ b = 9931 ∨ b = 9932 ∨ b = 9933 ∨ b = 9934 ∨ b = 9935 ∨ b = 9936 ∨ b = 9937 ∨ b = 9938 ∨ b = 9939 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9926
  · exact block_9927
  · exact block_9928
  · exact block_9929
  · exact block_9930
  · exact block_9931
  · exact block_9932
  · exact block_9933
  · exact block_9934
  · exact block_9935
  · exact block_9936
  · exact block_9937
  · exact block_9938
  · exact block_9939

end BFAsymptotic.ExactNode.CachedNode22
