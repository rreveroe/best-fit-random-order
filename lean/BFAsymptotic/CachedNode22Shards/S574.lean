import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8036 : block 8036 = true := by decide +kernel
private theorem block_8037 : block 8037 = true := by decide +kernel
private theorem block_8038 : block 8038 = true := by decide +kernel
private theorem block_8039 : block 8039 = true := by decide +kernel
private theorem block_8040 : block 8040 = true := by decide +kernel
private theorem block_8041 : block 8041 = true := by decide +kernel
private theorem block_8042 : block 8042 = true := by decide +kernel
private theorem block_8043 : block 8043 = true := by decide +kernel
private theorem block_8044 : block 8044 = true := by decide +kernel
private theorem block_8045 : block 8045 = true := by decide +kernel
private theorem block_8046 : block 8046 = true := by decide +kernel
private theorem block_8047 : block 8047 = true := by decide +kernel
private theorem block_8048 : block 8048 = true := by decide +kernel
private theorem block_8049 : block 8049 = true := by decide +kernel

theorem checked_S574 (b : ℕ) (hl : 8036 ≤ b) (hh : b < 8050) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8036 ∨ b = 8037 ∨ b = 8038 ∨ b = 8039 ∨ b = 8040 ∨ b = 8041 ∨ b = 8042 ∨ b = 8043 ∨ b = 8044 ∨ b = 8045 ∨ b = 8046 ∨ b = 8047 ∨ b = 8048 ∨ b = 8049 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8036
  · exact block_8037
  · exact block_8038
  · exact block_8039
  · exact block_8040
  · exact block_8041
  · exact block_8042
  · exact block_8043
  · exact block_8044
  · exact block_8045
  · exact block_8046
  · exact block_8047
  · exact block_8048
  · exact block_8049

end BFAsymptotic.ExactNode.CachedNode22
