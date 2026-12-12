import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10374 : block 10374 = true := by decide +kernel
private theorem block_10375 : block 10375 = true := by decide +kernel
private theorem block_10376 : block 10376 = true := by decide +kernel
private theorem block_10377 : block 10377 = true := by decide +kernel
private theorem block_10378 : block 10378 = true := by decide +kernel
private theorem block_10379 : block 10379 = true := by decide +kernel
private theorem block_10380 : block 10380 = true := by decide +kernel
private theorem block_10381 : block 10381 = true := by decide +kernel
private theorem block_10382 : block 10382 = true := by decide +kernel
private theorem block_10383 : block 10383 = true := by decide +kernel
private theorem block_10384 : block 10384 = true := by decide +kernel
private theorem block_10385 : block 10385 = true := by decide +kernel
private theorem block_10386 : block 10386 = true := by decide +kernel
private theorem block_10387 : block 10387 = true := by decide +kernel

theorem checked_S741 (b : ℕ) (hl : 10374 ≤ b) (hh : b < 10388) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10374 ∨ b = 10375 ∨ b = 10376 ∨ b = 10377 ∨ b = 10378 ∨ b = 10379 ∨ b = 10380 ∨ b = 10381 ∨ b = 10382 ∨ b = 10383 ∨ b = 10384 ∨ b = 10385 ∨ b = 10386 ∨ b = 10387 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10374
  · exact block_10375
  · exact block_10376
  · exact block_10377
  · exact block_10378
  · exact block_10379
  · exact block_10380
  · exact block_10381
  · exact block_10382
  · exact block_10383
  · exact block_10384
  · exact block_10385
  · exact block_10386
  · exact block_10387

end BFAsymptotic.ExactNode.CachedNode22
