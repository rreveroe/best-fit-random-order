import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9338 : block 9338 = true := by decide +kernel
private theorem block_9339 : block 9339 = true := by decide +kernel
private theorem block_9340 : block 9340 = true := by decide +kernel
private theorem block_9341 : block 9341 = true := by decide +kernel
private theorem block_9342 : block 9342 = true := by decide +kernel
private theorem block_9343 : block 9343 = true := by decide +kernel
private theorem block_9344 : block 9344 = true := by decide +kernel
private theorem block_9345 : block 9345 = true := by decide +kernel
private theorem block_9346 : block 9346 = true := by decide +kernel
private theorem block_9347 : block 9347 = true := by decide +kernel
private theorem block_9348 : block 9348 = true := by decide +kernel
private theorem block_9349 : block 9349 = true := by decide +kernel
private theorem block_9350 : block 9350 = true := by decide +kernel
private theorem block_9351 : block 9351 = true := by decide +kernel

theorem checked_S667 (b : ℕ) (hl : 9338 ≤ b) (hh : b < 9352) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9338 ∨ b = 9339 ∨ b = 9340 ∨ b = 9341 ∨ b = 9342 ∨ b = 9343 ∨ b = 9344 ∨ b = 9345 ∨ b = 9346 ∨ b = 9347 ∨ b = 9348 ∨ b = 9349 ∨ b = 9350 ∨ b = 9351 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9338
  · exact block_9339
  · exact block_9340
  · exact block_9341
  · exact block_9342
  · exact block_9343
  · exact block_9344
  · exact block_9345
  · exact block_9346
  · exact block_9347
  · exact block_9348
  · exact block_9349
  · exact block_9350
  · exact block_9351

end BFAsymptotic.ExactNode.CachedNode22
