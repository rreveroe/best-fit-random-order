import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4347 : block 4347 = true := by decide +kernel
private theorem block_4348 : block 4348 = true := by decide +kernel
private theorem block_4349 : block 4349 = true := by decide +kernel
private theorem block_4350 : block 4350 = true := by decide +kernel
private theorem block_4351 : block 4351 = true := by decide +kernel
private theorem block_4352 : block 4352 = true := by decide +kernel
private theorem block_4353 : block 4353 = true := by decide +kernel
private theorem block_4354 : block 4354 = true := by decide +kernel
private theorem block_4355 : block 4355 = true := by decide +kernel

theorem checked_S483 (b : ℕ) (hl : 4347 ≤ b) (hh : b < 4356) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4347 ∨ b = 4348 ∨ b = 4349 ∨ b = 4350 ∨ b = 4351 ∨ b = 4352 ∨ b = 4353 ∨ b = 4354 ∨ b = 4355 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4347
  · exact block_4348
  · exact block_4349
  · exact block_4350
  · exact block_4351
  · exact block_4352
  · exact block_4353
  · exact block_4354
  · exact block_4355

end BFAsymptotic.ExactNode.CachedNode16
