import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4928 : block 4928 = true := by decide +kernel
private theorem block_4929 : block 4929 = true := by decide +kernel
private theorem block_4930 : block 4930 = true := by decide +kernel
private theorem block_4931 : block 4931 = true := by decide +kernel
private theorem block_4932 : block 4932 = true := by decide +kernel
private theorem block_4933 : block 4933 = true := by decide +kernel
private theorem block_4934 : block 4934 = true := by decide +kernel
private theorem block_4935 : block 4935 = true := by decide +kernel
private theorem block_4936 : block 4936 = true := by decide +kernel
private theorem block_4937 : block 4937 = true := by decide +kernel
private theorem block_4938 : block 4938 = true := by decide +kernel
private theorem block_4939 : block 4939 = true := by decide +kernel
private theorem block_4940 : block 4940 = true := by decide +kernel
private theorem block_4941 : block 4941 = true := by decide +kernel

theorem checked_S352 (b : ℕ) (hl : 4928 ≤ b) (hh : b < 4942) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4928 ∨ b = 4929 ∨ b = 4930 ∨ b = 4931 ∨ b = 4932 ∨ b = 4933 ∨ b = 4934 ∨ b = 4935 ∨ b = 4936 ∨ b = 4937 ∨ b = 4938 ∨ b = 4939 ∨ b = 4940 ∨ b = 4941 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4928
  · exact block_4929
  · exact block_4930
  · exact block_4931
  · exact block_4932
  · exact block_4933
  · exact block_4934
  · exact block_4935
  · exact block_4936
  · exact block_4937
  · exact block_4938
  · exact block_4939
  · exact block_4940
  · exact block_4941

end BFAsymptotic.ExactNode.CachedNode22
