import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5950 : block 5950 = true := by decide +kernel
private theorem block_5951 : block 5951 = true := by decide +kernel
private theorem block_5952 : block 5952 = true := by decide +kernel
private theorem block_5953 : block 5953 = true := by decide +kernel
private theorem block_5954 : block 5954 = true := by decide +kernel
private theorem block_5955 : block 5955 = true := by decide +kernel
private theorem block_5956 : block 5956 = true := by decide +kernel
private theorem block_5957 : block 5957 = true := by decide +kernel
private theorem block_5958 : block 5958 = true := by decide +kernel
private theorem block_5959 : block 5959 = true := by decide +kernel
private theorem block_5960 : block 5960 = true := by decide +kernel
private theorem block_5961 : block 5961 = true := by decide +kernel
private theorem block_5962 : block 5962 = true := by decide +kernel
private theorem block_5963 : block 5963 = true := by decide +kernel

theorem checked_S425 (b : ℕ) (hl : 5950 ≤ b) (hh : b < 5964) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5950 ∨ b = 5951 ∨ b = 5952 ∨ b = 5953 ∨ b = 5954 ∨ b = 5955 ∨ b = 5956 ∨ b = 5957 ∨ b = 5958 ∨ b = 5959 ∨ b = 5960 ∨ b = 5961 ∨ b = 5962 ∨ b = 5963 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5950
  · exact block_5951
  · exact block_5952
  · exact block_5953
  · exact block_5954
  · exact block_5955
  · exact block_5956
  · exact block_5957
  · exact block_5958
  · exact block_5959
  · exact block_5960
  · exact block_5961
  · exact block_5962
  · exact block_5963

end BFAsymptotic.ExactNode.CachedNode22
