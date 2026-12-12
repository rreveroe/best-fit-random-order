import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4956 : block 4956 = true := by decide +kernel
private theorem block_4957 : block 4957 = true := by decide +kernel
private theorem block_4958 : block 4958 = true := by decide +kernel
private theorem block_4959 : block 4959 = true := by decide +kernel
private theorem block_4960 : block 4960 = true := by decide +kernel
private theorem block_4961 : block 4961 = true := by decide +kernel
private theorem block_4962 : block 4962 = true := by decide +kernel
private theorem block_4963 : block 4963 = true := by decide +kernel
private theorem block_4964 : block 4964 = true := by decide +kernel
private theorem block_4965 : block 4965 = true := by decide +kernel
private theorem block_4966 : block 4966 = true := by decide +kernel
private theorem block_4967 : block 4967 = true := by decide +kernel
private theorem block_4968 : block 4968 = true := by decide +kernel
private theorem block_4969 : block 4969 = true := by decide +kernel

theorem checked_S354 (b : ℕ) (hl : 4956 ≤ b) (hh : b < 4970) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4956 ∨ b = 4957 ∨ b = 4958 ∨ b = 4959 ∨ b = 4960 ∨ b = 4961 ∨ b = 4962 ∨ b = 4963 ∨ b = 4964 ∨ b = 4965 ∨ b = 4966 ∨ b = 4967 ∨ b = 4968 ∨ b = 4969 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4956
  · exact block_4957
  · exact block_4958
  · exact block_4959
  · exact block_4960
  · exact block_4961
  · exact block_4962
  · exact block_4963
  · exact block_4964
  · exact block_4965
  · exact block_4966
  · exact block_4967
  · exact block_4968
  · exact block_4969

end BFAsymptotic.ExactNode.CachedNode22
