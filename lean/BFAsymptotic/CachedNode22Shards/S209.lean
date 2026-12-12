import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2926 : block 2926 = true := by decide +kernel
private theorem block_2927 : block 2927 = true := by decide +kernel
private theorem block_2928 : block 2928 = true := by decide +kernel
private theorem block_2929 : block 2929 = true := by decide +kernel
private theorem block_2930 : block 2930 = true := by decide +kernel
private theorem block_2931 : block 2931 = true := by decide +kernel
private theorem block_2932 : block 2932 = true := by decide +kernel
private theorem block_2933 : block 2933 = true := by decide +kernel
private theorem block_2934 : block 2934 = true := by decide +kernel
private theorem block_2935 : block 2935 = true := by decide +kernel
private theorem block_2936 : block 2936 = true := by decide +kernel
private theorem block_2937 : block 2937 = true := by decide +kernel
private theorem block_2938 : block 2938 = true := by decide +kernel
private theorem block_2939 : block 2939 = true := by decide +kernel

theorem checked_S209 (b : ℕ) (hl : 2926 ≤ b) (hh : b < 2940) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2926 ∨ b = 2927 ∨ b = 2928 ∨ b = 2929 ∨ b = 2930 ∨ b = 2931 ∨ b = 2932 ∨ b = 2933 ∨ b = 2934 ∨ b = 2935 ∨ b = 2936 ∨ b = 2937 ∨ b = 2938 ∨ b = 2939 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2926
  · exact block_2927
  · exact block_2928
  · exact block_2929
  · exact block_2930
  · exact block_2931
  · exact block_2932
  · exact block_2933
  · exact block_2934
  · exact block_2935
  · exact block_2936
  · exact block_2937
  · exact block_2938
  · exact block_2939

end BFAsymptotic.ExactNode.CachedNode22
