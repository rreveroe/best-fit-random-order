import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4149 : block 4149 = true := by decide +kernel
private theorem block_4150 : block 4150 = true := by decide +kernel
private theorem block_4151 : block 4151 = true := by decide +kernel
private theorem block_4152 : block 4152 = true := by decide +kernel
private theorem block_4153 : block 4153 = true := by decide +kernel
private theorem block_4154 : block 4154 = true := by decide +kernel
private theorem block_4155 : block 4155 = true := by decide +kernel
private theorem block_4156 : block 4156 = true := by decide +kernel
private theorem block_4157 : block 4157 = true := by decide +kernel

theorem checked_S461 (b : ℕ) (hl : 4149 ≤ b) (hh : b < 4158) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4149 ∨ b = 4150 ∨ b = 4151 ∨ b = 4152 ∨ b = 4153 ∨ b = 4154 ∨ b = 4155 ∨ b = 4156 ∨ b = 4157 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4149
  · exact block_4150
  · exact block_4151
  · exact block_4152
  · exact block_4153
  · exact block_4154
  · exact block_4155
  · exact block_4156
  · exact block_4157

end BFAsymptotic.ExactNode.CachedNode16
