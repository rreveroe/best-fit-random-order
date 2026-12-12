import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11340 : block 11340 = true := by decide +kernel
private theorem block_11341 : block 11341 = true := by decide +kernel
private theorem block_11342 : block 11342 = true := by decide +kernel
private theorem block_11343 : block 11343 = true := by decide +kernel
private theorem block_11344 : block 11344 = true := by decide +kernel
private theorem block_11345 : block 11345 = true := by decide +kernel
private theorem block_11346 : block 11346 = true := by decide +kernel
private theorem block_11347 : block 11347 = true := by decide +kernel
private theorem block_11348 : block 11348 = true := by decide +kernel
private theorem block_11349 : block 11349 = true := by decide +kernel
private theorem block_11350 : block 11350 = true := by decide +kernel
private theorem block_11351 : block 11351 = true := by decide +kernel
private theorem block_11352 : block 11352 = true := by decide +kernel
private theorem block_11353 : block 11353 = true := by decide +kernel

theorem checked_S810 (b : ℕ) (hl : 11340 ≤ b) (hh : b < 11354) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11340 ∨ b = 11341 ∨ b = 11342 ∨ b = 11343 ∨ b = 11344 ∨ b = 11345 ∨ b = 11346 ∨ b = 11347 ∨ b = 11348 ∨ b = 11349 ∨ b = 11350 ∨ b = 11351 ∨ b = 11352 ∨ b = 11353 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11340
  · exact block_11341
  · exact block_11342
  · exact block_11343
  · exact block_11344
  · exact block_11345
  · exact block_11346
  · exact block_11347
  · exact block_11348
  · exact block_11349
  · exact block_11350
  · exact block_11351
  · exact block_11352
  · exact block_11353

end BFAsymptotic.ExactNode.CachedNode22
