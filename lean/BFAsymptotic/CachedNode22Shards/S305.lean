import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4270 : block 4270 = true := by decide +kernel
private theorem block_4271 : block 4271 = true := by decide +kernel
private theorem block_4272 : block 4272 = true := by decide +kernel
private theorem block_4273 : block 4273 = true := by decide +kernel
private theorem block_4274 : block 4274 = true := by decide +kernel
private theorem block_4275 : block 4275 = true := by decide +kernel
private theorem block_4276 : block 4276 = true := by decide +kernel
private theorem block_4277 : block 4277 = true := by decide +kernel
private theorem block_4278 : block 4278 = true := by decide +kernel
private theorem block_4279 : block 4279 = true := by decide +kernel
private theorem block_4280 : block 4280 = true := by decide +kernel
private theorem block_4281 : block 4281 = true := by decide +kernel
private theorem block_4282 : block 4282 = true := by decide +kernel
private theorem block_4283 : block 4283 = true := by decide +kernel

theorem checked_S305 (b : ℕ) (hl : 4270 ≤ b) (hh : b < 4284) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4270 ∨ b = 4271 ∨ b = 4272 ∨ b = 4273 ∨ b = 4274 ∨ b = 4275 ∨ b = 4276 ∨ b = 4277 ∨ b = 4278 ∨ b = 4279 ∨ b = 4280 ∨ b = 4281 ∨ b = 4282 ∨ b = 4283 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4270
  · exact block_4271
  · exact block_4272
  · exact block_4273
  · exact block_4274
  · exact block_4275
  · exact block_4276
  · exact block_4277
  · exact block_4278
  · exact block_4279
  · exact block_4280
  · exact block_4281
  · exact block_4282
  · exact block_4283

end BFAsymptotic.ExactNode.CachedNode22
