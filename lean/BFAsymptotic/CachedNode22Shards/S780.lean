import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10920 : block 10920 = true := by decide +kernel
private theorem block_10921 : block 10921 = true := by decide +kernel
private theorem block_10922 : block 10922 = true := by decide +kernel
private theorem block_10923 : block 10923 = true := by decide +kernel
private theorem block_10924 : block 10924 = true := by decide +kernel
private theorem block_10925 : block 10925 = true := by decide +kernel
private theorem block_10926 : block 10926 = true := by decide +kernel
private theorem block_10927 : block 10927 = true := by decide +kernel
private theorem block_10928 : block 10928 = true := by decide +kernel
private theorem block_10929 : block 10929 = true := by decide +kernel
private theorem block_10930 : block 10930 = true := by decide +kernel
private theorem block_10931 : block 10931 = true := by decide +kernel
private theorem block_10932 : block 10932 = true := by decide +kernel
private theorem block_10933 : block 10933 = true := by decide +kernel

theorem checked_S780 (b : ℕ) (hl : 10920 ≤ b) (hh : b < 10934) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10920 ∨ b = 10921 ∨ b = 10922 ∨ b = 10923 ∨ b = 10924 ∨ b = 10925 ∨ b = 10926 ∨ b = 10927 ∨ b = 10928 ∨ b = 10929 ∨ b = 10930 ∨ b = 10931 ∨ b = 10932 ∨ b = 10933 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10920
  · exact block_10921
  · exact block_10922
  · exact block_10923
  · exact block_10924
  · exact block_10925
  · exact block_10926
  · exact block_10927
  · exact block_10928
  · exact block_10929
  · exact block_10930
  · exact block_10931
  · exact block_10932
  · exact block_10933

end BFAsymptotic.ExactNode.CachedNode22
