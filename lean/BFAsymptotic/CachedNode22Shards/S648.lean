import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9072 : block 9072 = true := by decide +kernel
private theorem block_9073 : block 9073 = true := by decide +kernel
private theorem block_9074 : block 9074 = true := by decide +kernel
private theorem block_9075 : block 9075 = true := by decide +kernel
private theorem block_9076 : block 9076 = true := by decide +kernel
private theorem block_9077 : block 9077 = true := by decide +kernel
private theorem block_9078 : block 9078 = true := by decide +kernel
private theorem block_9079 : block 9079 = true := by decide +kernel
private theorem block_9080 : block 9080 = true := by decide +kernel
private theorem block_9081 : block 9081 = true := by decide +kernel
private theorem block_9082 : block 9082 = true := by decide +kernel
private theorem block_9083 : block 9083 = true := by decide +kernel
private theorem block_9084 : block 9084 = true := by decide +kernel
private theorem block_9085 : block 9085 = true := by decide +kernel

theorem checked_S648 (b : ℕ) (hl : 9072 ≤ b) (hh : b < 9086) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9072 ∨ b = 9073 ∨ b = 9074 ∨ b = 9075 ∨ b = 9076 ∨ b = 9077 ∨ b = 9078 ∨ b = 9079 ∨ b = 9080 ∨ b = 9081 ∨ b = 9082 ∨ b = 9083 ∨ b = 9084 ∨ b = 9085 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9072
  · exact block_9073
  · exact block_9074
  · exact block_9075
  · exact block_9076
  · exact block_9077
  · exact block_9078
  · exact block_9079
  · exact block_9080
  · exact block_9081
  · exact block_9082
  · exact block_9083
  · exact block_9084
  · exact block_9085

end BFAsymptotic.ExactNode.CachedNode22
