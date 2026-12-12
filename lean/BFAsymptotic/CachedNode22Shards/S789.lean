import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11046 : block 11046 = true := by decide +kernel
private theorem block_11047 : block 11047 = true := by decide +kernel
private theorem block_11048 : block 11048 = true := by decide +kernel
private theorem block_11049 : block 11049 = true := by decide +kernel
private theorem block_11050 : block 11050 = true := by decide +kernel
private theorem block_11051 : block 11051 = true := by decide +kernel
private theorem block_11052 : block 11052 = true := by decide +kernel
private theorem block_11053 : block 11053 = true := by decide +kernel
private theorem block_11054 : block 11054 = true := by decide +kernel
private theorem block_11055 : block 11055 = true := by decide +kernel
private theorem block_11056 : block 11056 = true := by decide +kernel
private theorem block_11057 : block 11057 = true := by decide +kernel
private theorem block_11058 : block 11058 = true := by decide +kernel
private theorem block_11059 : block 11059 = true := by decide +kernel

theorem checked_S789 (b : ℕ) (hl : 11046 ≤ b) (hh : b < 11060) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11046 ∨ b = 11047 ∨ b = 11048 ∨ b = 11049 ∨ b = 11050 ∨ b = 11051 ∨ b = 11052 ∨ b = 11053 ∨ b = 11054 ∨ b = 11055 ∨ b = 11056 ∨ b = 11057 ∨ b = 11058 ∨ b = 11059 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11046
  · exact block_11047
  · exact block_11048
  · exact block_11049
  · exact block_11050
  · exact block_11051
  · exact block_11052
  · exact block_11053
  · exact block_11054
  · exact block_11055
  · exact block_11056
  · exact block_11057
  · exact block_11058
  · exact block_11059

end BFAsymptotic.ExactNode.CachedNode22
