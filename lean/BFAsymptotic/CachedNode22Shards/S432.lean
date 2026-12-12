import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6048 : block 6048 = true := by decide +kernel
private theorem block_6049 : block 6049 = true := by decide +kernel
private theorem block_6050 : block 6050 = true := by decide +kernel
private theorem block_6051 : block 6051 = true := by decide +kernel
private theorem block_6052 : block 6052 = true := by decide +kernel
private theorem block_6053 : block 6053 = true := by decide +kernel
private theorem block_6054 : block 6054 = true := by decide +kernel
private theorem block_6055 : block 6055 = true := by decide +kernel
private theorem block_6056 : block 6056 = true := by decide +kernel
private theorem block_6057 : block 6057 = true := by decide +kernel
private theorem block_6058 : block 6058 = true := by decide +kernel
private theorem block_6059 : block 6059 = true := by decide +kernel
private theorem block_6060 : block 6060 = true := by decide +kernel
private theorem block_6061 : block 6061 = true := by decide +kernel

theorem checked_S432 (b : ℕ) (hl : 6048 ≤ b) (hh : b < 6062) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6048 ∨ b = 6049 ∨ b = 6050 ∨ b = 6051 ∨ b = 6052 ∨ b = 6053 ∨ b = 6054 ∨ b = 6055 ∨ b = 6056 ∨ b = 6057 ∨ b = 6058 ∨ b = 6059 ∨ b = 6060 ∨ b = 6061 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6048
  · exact block_6049
  · exact block_6050
  · exact block_6051
  · exact block_6052
  · exact block_6053
  · exact block_6054
  · exact block_6055
  · exact block_6056
  · exact block_6057
  · exact block_6058
  · exact block_6059
  · exact block_6060
  · exact block_6061

end BFAsymptotic.ExactNode.CachedNode22
