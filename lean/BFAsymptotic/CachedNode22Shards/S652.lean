import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9128 : block 9128 = true := by decide +kernel
private theorem block_9129 : block 9129 = true := by decide +kernel
private theorem block_9130 : block 9130 = true := by decide +kernel
private theorem block_9131 : block 9131 = true := by decide +kernel
private theorem block_9132 : block 9132 = true := by decide +kernel
private theorem block_9133 : block 9133 = true := by decide +kernel
private theorem block_9134 : block 9134 = true := by decide +kernel
private theorem block_9135 : block 9135 = true := by decide +kernel
private theorem block_9136 : block 9136 = true := by decide +kernel
private theorem block_9137 : block 9137 = true := by decide +kernel
private theorem block_9138 : block 9138 = true := by decide +kernel
private theorem block_9139 : block 9139 = true := by decide +kernel
private theorem block_9140 : block 9140 = true := by decide +kernel
private theorem block_9141 : block 9141 = true := by decide +kernel

theorem checked_S652 (b : ℕ) (hl : 9128 ≤ b) (hh : b < 9142) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9128 ∨ b = 9129 ∨ b = 9130 ∨ b = 9131 ∨ b = 9132 ∨ b = 9133 ∨ b = 9134 ∨ b = 9135 ∨ b = 9136 ∨ b = 9137 ∨ b = 9138 ∨ b = 9139 ∨ b = 9140 ∨ b = 9141 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9128
  · exact block_9129
  · exact block_9130
  · exact block_9131
  · exact block_9132
  · exact block_9133
  · exact block_9134
  · exact block_9135
  · exact block_9136
  · exact block_9137
  · exact block_9138
  · exact block_9139
  · exact block_9140
  · exact block_9141

end BFAsymptotic.ExactNode.CachedNode22
