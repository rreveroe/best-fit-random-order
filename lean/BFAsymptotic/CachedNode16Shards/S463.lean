import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4167 : block 4167 = true := by decide +kernel
private theorem block_4168 : block 4168 = true := by decide +kernel
private theorem block_4169 : block 4169 = true := by decide +kernel
private theorem block_4170 : block 4170 = true := by decide +kernel
private theorem block_4171 : block 4171 = true := by decide +kernel
private theorem block_4172 : block 4172 = true := by decide +kernel
private theorem block_4173 : block 4173 = true := by decide +kernel
private theorem block_4174 : block 4174 = true := by decide +kernel
private theorem block_4175 : block 4175 = true := by decide +kernel

theorem checked_S463 (b : ℕ) (hl : 4167 ≤ b) (hh : b < 4176) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4167 ∨ b = 4168 ∨ b = 4169 ∨ b = 4170 ∨ b = 4171 ∨ b = 4172 ∨ b = 4173 ∨ b = 4174 ∨ b = 4175 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4167
  · exact block_4168
  · exact block_4169
  · exact block_4170
  · exact block_4171
  · exact block_4172
  · exact block_4173
  · exact block_4174
  · exact block_4175

end BFAsymptotic.ExactNode.CachedNode16
