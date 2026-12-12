import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7952 : block 7952 = true := by decide +kernel
private theorem block_7953 : block 7953 = true := by decide +kernel
private theorem block_7954 : block 7954 = true := by decide +kernel
private theorem block_7955 : block 7955 = true := by decide +kernel
private theorem block_7956 : block 7956 = true := by decide +kernel
private theorem block_7957 : block 7957 = true := by decide +kernel
private theorem block_7958 : block 7958 = true := by decide +kernel
private theorem block_7959 : block 7959 = true := by decide +kernel
private theorem block_7960 : block 7960 = true := by decide +kernel
private theorem block_7961 : block 7961 = true := by decide +kernel
private theorem block_7962 : block 7962 = true := by decide +kernel
private theorem block_7963 : block 7963 = true := by decide +kernel
private theorem block_7964 : block 7964 = true := by decide +kernel
private theorem block_7965 : block 7965 = true := by decide +kernel

theorem checked_S568 (b : ℕ) (hl : 7952 ≤ b) (hh : b < 7966) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7952 ∨ b = 7953 ∨ b = 7954 ∨ b = 7955 ∨ b = 7956 ∨ b = 7957 ∨ b = 7958 ∨ b = 7959 ∨ b = 7960 ∨ b = 7961 ∨ b = 7962 ∨ b = 7963 ∨ b = 7964 ∨ b = 7965 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7952
  · exact block_7953
  · exact block_7954
  · exact block_7955
  · exact block_7956
  · exact block_7957
  · exact block_7958
  · exact block_7959
  · exact block_7960
  · exact block_7961
  · exact block_7962
  · exact block_7963
  · exact block_7964
  · exact block_7965

end BFAsymptotic.ExactNode.CachedNode22
