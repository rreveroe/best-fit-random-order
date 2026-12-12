import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10346 : block 10346 = true := by decide +kernel
private theorem block_10347 : block 10347 = true := by decide +kernel
private theorem block_10348 : block 10348 = true := by decide +kernel
private theorem block_10349 : block 10349 = true := by decide +kernel
private theorem block_10350 : block 10350 = true := by decide +kernel
private theorem block_10351 : block 10351 = true := by decide +kernel
private theorem block_10352 : block 10352 = true := by decide +kernel
private theorem block_10353 : block 10353 = true := by decide +kernel
private theorem block_10354 : block 10354 = true := by decide +kernel
private theorem block_10355 : block 10355 = true := by decide +kernel
private theorem block_10356 : block 10356 = true := by decide +kernel
private theorem block_10357 : block 10357 = true := by decide +kernel
private theorem block_10358 : block 10358 = true := by decide +kernel
private theorem block_10359 : block 10359 = true := by decide +kernel

theorem checked_S739 (b : ℕ) (hl : 10346 ≤ b) (hh : b < 10360) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10346 ∨ b = 10347 ∨ b = 10348 ∨ b = 10349 ∨ b = 10350 ∨ b = 10351 ∨ b = 10352 ∨ b = 10353 ∨ b = 10354 ∨ b = 10355 ∨ b = 10356 ∨ b = 10357 ∨ b = 10358 ∨ b = 10359 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10346
  · exact block_10347
  · exact block_10348
  · exact block_10349
  · exact block_10350
  · exact block_10351
  · exact block_10352
  · exact block_10353
  · exact block_10354
  · exact block_10355
  · exact block_10356
  · exact block_10357
  · exact block_10358
  · exact block_10359

end BFAsymptotic.ExactNode.CachedNode22
