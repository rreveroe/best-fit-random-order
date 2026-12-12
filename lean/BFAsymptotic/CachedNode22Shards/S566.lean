import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7924 : block 7924 = true := by decide +kernel
private theorem block_7925 : block 7925 = true := by decide +kernel
private theorem block_7926 : block 7926 = true := by decide +kernel
private theorem block_7927 : block 7927 = true := by decide +kernel
private theorem block_7928 : block 7928 = true := by decide +kernel
private theorem block_7929 : block 7929 = true := by decide +kernel
private theorem block_7930 : block 7930 = true := by decide +kernel
private theorem block_7931 : block 7931 = true := by decide +kernel
private theorem block_7932 : block 7932 = true := by decide +kernel
private theorem block_7933 : block 7933 = true := by decide +kernel
private theorem block_7934 : block 7934 = true := by decide +kernel
private theorem block_7935 : block 7935 = true := by decide +kernel
private theorem block_7936 : block 7936 = true := by decide +kernel
private theorem block_7937 : block 7937 = true := by decide +kernel

theorem checked_S566 (b : ℕ) (hl : 7924 ≤ b) (hh : b < 7938) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7924 ∨ b = 7925 ∨ b = 7926 ∨ b = 7927 ∨ b = 7928 ∨ b = 7929 ∨ b = 7930 ∨ b = 7931 ∨ b = 7932 ∨ b = 7933 ∨ b = 7934 ∨ b = 7935 ∨ b = 7936 ∨ b = 7937 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7924
  · exact block_7925
  · exact block_7926
  · exact block_7927
  · exact block_7928
  · exact block_7929
  · exact block_7930
  · exact block_7931
  · exact block_7932
  · exact block_7933
  · exact block_7934
  · exact block_7935
  · exact block_7936
  · exact block_7937

end BFAsymptotic.ExactNode.CachedNode22
