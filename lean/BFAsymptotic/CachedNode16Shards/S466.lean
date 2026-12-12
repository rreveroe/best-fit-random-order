import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4194 : block 4194 = true := by decide +kernel
private theorem block_4195 : block 4195 = true := by decide +kernel
private theorem block_4196 : block 4196 = true := by decide +kernel
private theorem block_4197 : block 4197 = true := by decide +kernel
private theorem block_4198 : block 4198 = true := by decide +kernel
private theorem block_4199 : block 4199 = true := by decide +kernel
private theorem block_4200 : block 4200 = true := by decide +kernel
private theorem block_4201 : block 4201 = true := by decide +kernel
private theorem block_4202 : block 4202 = true := by decide +kernel

theorem checked_S466 (b : ℕ) (hl : 4194 ≤ b) (hh : b < 4203) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4194 ∨ b = 4195 ∨ b = 4196 ∨ b = 4197 ∨ b = 4198 ∨ b = 4199 ∨ b = 4200 ∨ b = 4201 ∨ b = 4202 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4194
  · exact block_4195
  · exact block_4196
  · exact block_4197
  · exact block_4198
  · exact block_4199
  · exact block_4200
  · exact block_4201
  · exact block_4202

end BFAsymptotic.ExactNode.CachedNode16
