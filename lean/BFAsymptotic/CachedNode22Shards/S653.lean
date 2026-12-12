import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9142 : block 9142 = true := by decide +kernel
private theorem block_9143 : block 9143 = true := by decide +kernel
private theorem block_9144 : block 9144 = true := by decide +kernel
private theorem block_9145 : block 9145 = true := by decide +kernel
private theorem block_9146 : block 9146 = true := by decide +kernel
private theorem block_9147 : block 9147 = true := by decide +kernel
private theorem block_9148 : block 9148 = true := by decide +kernel
private theorem block_9149 : block 9149 = true := by decide +kernel
private theorem block_9150 : block 9150 = true := by decide +kernel
private theorem block_9151 : block 9151 = true := by decide +kernel
private theorem block_9152 : block 9152 = true := by decide +kernel
private theorem block_9153 : block 9153 = true := by decide +kernel
private theorem block_9154 : block 9154 = true := by decide +kernel
private theorem block_9155 : block 9155 = true := by decide +kernel

theorem checked_S653 (b : ℕ) (hl : 9142 ≤ b) (hh : b < 9156) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9142 ∨ b = 9143 ∨ b = 9144 ∨ b = 9145 ∨ b = 9146 ∨ b = 9147 ∨ b = 9148 ∨ b = 9149 ∨ b = 9150 ∨ b = 9151 ∨ b = 9152 ∨ b = 9153 ∨ b = 9154 ∨ b = 9155 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9142
  · exact block_9143
  · exact block_9144
  · exact block_9145
  · exact block_9146
  · exact block_9147
  · exact block_9148
  · exact block_9149
  · exact block_9150
  · exact block_9151
  · exact block_9152
  · exact block_9153
  · exact block_9154
  · exact block_9155

end BFAsymptotic.ExactNode.CachedNode22
