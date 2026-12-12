import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4340 : block 4340 = true := by decide +kernel
private theorem block_4341 : block 4341 = true := by decide +kernel
private theorem block_4342 : block 4342 = true := by decide +kernel
private theorem block_4343 : block 4343 = true := by decide +kernel
private theorem block_4344 : block 4344 = true := by decide +kernel
private theorem block_4345 : block 4345 = true := by decide +kernel
private theorem block_4346 : block 4346 = true := by decide +kernel
private theorem block_4347 : block 4347 = true := by decide +kernel
private theorem block_4348 : block 4348 = true := by decide +kernel
private theorem block_4349 : block 4349 = true := by decide +kernel
private theorem block_4350 : block 4350 = true := by decide +kernel
private theorem block_4351 : block 4351 = true := by decide +kernel
private theorem block_4352 : block 4352 = true := by decide +kernel
private theorem block_4353 : block 4353 = true := by decide +kernel

theorem checked_S310 (b : ℕ) (hl : 4340 ≤ b) (hh : b < 4354) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4340 ∨ b = 4341 ∨ b = 4342 ∨ b = 4343 ∨ b = 4344 ∨ b = 4345 ∨ b = 4346 ∨ b = 4347 ∨ b = 4348 ∨ b = 4349 ∨ b = 4350 ∨ b = 4351 ∨ b = 4352 ∨ b = 4353 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4340
  · exact block_4341
  · exact block_4342
  · exact block_4343
  · exact block_4344
  · exact block_4345
  · exact block_4346
  · exact block_4347
  · exact block_4348
  · exact block_4349
  · exact block_4350
  · exact block_4351
  · exact block_4352
  · exact block_4353

end BFAsymptotic.ExactNode.CachedNode22
