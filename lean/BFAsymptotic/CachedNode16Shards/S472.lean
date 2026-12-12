import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4248 : block 4248 = true := by decide +kernel
private theorem block_4249 : block 4249 = true := by decide +kernel
private theorem block_4250 : block 4250 = true := by decide +kernel
private theorem block_4251 : block 4251 = true := by decide +kernel
private theorem block_4252 : block 4252 = true := by decide +kernel
private theorem block_4253 : block 4253 = true := by decide +kernel
private theorem block_4254 : block 4254 = true := by decide +kernel
private theorem block_4255 : block 4255 = true := by decide +kernel
private theorem block_4256 : block 4256 = true := by decide +kernel

theorem checked_S472 (b : ℕ) (hl : 4248 ≤ b) (hh : b < 4257) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4248 ∨ b = 4249 ∨ b = 4250 ∨ b = 4251 ∨ b = 4252 ∨ b = 4253 ∨ b = 4254 ∨ b = 4255 ∨ b = 4256 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4248
  · exact block_4249
  · exact block_4250
  · exact block_4251
  · exact block_4252
  · exact block_4253
  · exact block_4254
  · exact block_4255
  · exact block_4256

end BFAsymptotic.ExactNode.CachedNode16
