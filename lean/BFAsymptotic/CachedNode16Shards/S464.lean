import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4176 : block 4176 = true := by decide +kernel
private theorem block_4177 : block 4177 = true := by decide +kernel
private theorem block_4178 : block 4178 = true := by decide +kernel
private theorem block_4179 : block 4179 = true := by decide +kernel
private theorem block_4180 : block 4180 = true := by decide +kernel
private theorem block_4181 : block 4181 = true := by decide +kernel
private theorem block_4182 : block 4182 = true := by decide +kernel
private theorem block_4183 : block 4183 = true := by decide +kernel
private theorem block_4184 : block 4184 = true := by decide +kernel

theorem checked_S464 (b : ℕ) (hl : 4176 ≤ b) (hh : b < 4185) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4176 ∨ b = 4177 ∨ b = 4178 ∨ b = 4179 ∨ b = 4180 ∨ b = 4181 ∨ b = 4182 ∨ b = 4183 ∨ b = 4184 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4176
  · exact block_4177
  · exact block_4178
  · exact block_4179
  · exact block_4180
  · exact block_4181
  · exact block_4182
  · exact block_4183
  · exact block_4184

end BFAsymptotic.ExactNode.CachedNode16
