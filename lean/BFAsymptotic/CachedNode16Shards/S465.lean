import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4185 : block 4185 = true := by decide +kernel
private theorem block_4186 : block 4186 = true := by decide +kernel
private theorem block_4187 : block 4187 = true := by decide +kernel
private theorem block_4188 : block 4188 = true := by decide +kernel
private theorem block_4189 : block 4189 = true := by decide +kernel
private theorem block_4190 : block 4190 = true := by decide +kernel
private theorem block_4191 : block 4191 = true := by decide +kernel
private theorem block_4192 : block 4192 = true := by decide +kernel
private theorem block_4193 : block 4193 = true := by decide +kernel

theorem checked_S465 (b : ℕ) (hl : 4185 ≤ b) (hh : b < 4194) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4185 ∨ b = 4186 ∨ b = 4187 ∨ b = 4188 ∨ b = 4189 ∨ b = 4190 ∨ b = 4191 ∨ b = 4192 ∨ b = 4193 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4185
  · exact block_4186
  · exact block_4187
  · exact block_4188
  · exact block_4189
  · exact block_4190
  · exact block_4191
  · exact block_4192
  · exact block_4193

end BFAsymptotic.ExactNode.CachedNode16
