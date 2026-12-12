import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7336 : block 7336 = true := by decide +kernel
private theorem block_7337 : block 7337 = true := by decide +kernel
private theorem block_7338 : block 7338 = true := by decide +kernel
private theorem block_7339 : block 7339 = true := by decide +kernel
private theorem block_7340 : block 7340 = true := by decide +kernel
private theorem block_7341 : block 7341 = true := by decide +kernel
private theorem block_7342 : block 7342 = true := by decide +kernel
private theorem block_7343 : block 7343 = true := by decide +kernel
private theorem block_7344 : block 7344 = true := by decide +kernel
private theorem block_7345 : block 7345 = true := by decide +kernel
private theorem block_7346 : block 7346 = true := by decide +kernel
private theorem block_7347 : block 7347 = true := by decide +kernel
private theorem block_7348 : block 7348 = true := by decide +kernel
private theorem block_7349 : block 7349 = true := by decide +kernel

theorem checked_S524 (b : ℕ) (hl : 7336 ≤ b) (hh : b < 7350) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7336 ∨ b = 7337 ∨ b = 7338 ∨ b = 7339 ∨ b = 7340 ∨ b = 7341 ∨ b = 7342 ∨ b = 7343 ∨ b = 7344 ∨ b = 7345 ∨ b = 7346 ∨ b = 7347 ∨ b = 7348 ∨ b = 7349 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7336
  · exact block_7337
  · exact block_7338
  · exact block_7339
  · exact block_7340
  · exact block_7341
  · exact block_7342
  · exact block_7343
  · exact block_7344
  · exact block_7345
  · exact block_7346
  · exact block_7347
  · exact block_7348
  · exact block_7349

end BFAsymptotic.ExactNode.CachedNode22
