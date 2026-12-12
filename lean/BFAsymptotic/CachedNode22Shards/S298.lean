import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4172 : block 4172 = true := by decide +kernel
private theorem block_4173 : block 4173 = true := by decide +kernel
private theorem block_4174 : block 4174 = true := by decide +kernel
private theorem block_4175 : block 4175 = true := by decide +kernel
private theorem block_4176 : block 4176 = true := by decide +kernel
private theorem block_4177 : block 4177 = true := by decide +kernel
private theorem block_4178 : block 4178 = true := by decide +kernel
private theorem block_4179 : block 4179 = true := by decide +kernel
private theorem block_4180 : block 4180 = true := by decide +kernel
private theorem block_4181 : block 4181 = true := by decide +kernel
private theorem block_4182 : block 4182 = true := by decide +kernel
private theorem block_4183 : block 4183 = true := by decide +kernel
private theorem block_4184 : block 4184 = true := by decide +kernel
private theorem block_4185 : block 4185 = true := by decide +kernel

theorem checked_S298 (b : ℕ) (hl : 4172 ≤ b) (hh : b < 4186) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4172 ∨ b = 4173 ∨ b = 4174 ∨ b = 4175 ∨ b = 4176 ∨ b = 4177 ∨ b = 4178 ∨ b = 4179 ∨ b = 4180 ∨ b = 4181 ∨ b = 4182 ∨ b = 4183 ∨ b = 4184 ∨ b = 4185 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4172
  · exact block_4173
  · exact block_4174
  · exact block_4175
  · exact block_4176
  · exact block_4177
  · exact block_4178
  · exact block_4179
  · exact block_4180
  · exact block_4181
  · exact block_4182
  · exact block_4183
  · exact block_4184
  · exact block_4185

end BFAsymptotic.ExactNode.CachedNode22
