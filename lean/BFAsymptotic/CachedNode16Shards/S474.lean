import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4266 : block 4266 = true := by decide +kernel
private theorem block_4267 : block 4267 = true := by decide +kernel
private theorem block_4268 : block 4268 = true := by decide +kernel
private theorem block_4269 : block 4269 = true := by decide +kernel
private theorem block_4270 : block 4270 = true := by decide +kernel
private theorem block_4271 : block 4271 = true := by decide +kernel
private theorem block_4272 : block 4272 = true := by decide +kernel
private theorem block_4273 : block 4273 = true := by decide +kernel
private theorem block_4274 : block 4274 = true := by decide +kernel

theorem checked_S474 (b : ℕ) (hl : 4266 ≤ b) (hh : b < 4275) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4266 ∨ b = 4267 ∨ b = 4268 ∨ b = 4269 ∨ b = 4270 ∨ b = 4271 ∨ b = 4272 ∨ b = 4273 ∨ b = 4274 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4266
  · exact block_4267
  · exact block_4268
  · exact block_4269
  · exact block_4270
  · exact block_4271
  · exact block_4272
  · exact block_4273
  · exact block_4274

end BFAsymptotic.ExactNode.CachedNode16
