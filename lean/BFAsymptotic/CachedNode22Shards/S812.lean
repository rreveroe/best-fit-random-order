import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11368 : block 11368 = true := by decide +kernel
private theorem block_11369 : block 11369 = true := by decide +kernel
private theorem block_11370 : block 11370 = true := by decide +kernel
private theorem block_11371 : block 11371 = true := by decide +kernel
private theorem block_11372 : block 11372 = true := by decide +kernel
private theorem block_11373 : block 11373 = true := by decide +kernel
private theorem block_11374 : block 11374 = true := by decide +kernel
private theorem block_11375 : block 11375 = true := by decide +kernel
private theorem block_11376 : block 11376 = true := by decide +kernel
private theorem block_11377 : block 11377 = true := by decide +kernel
private theorem block_11378 : block 11378 = true := by decide +kernel
private theorem block_11379 : block 11379 = true := by decide +kernel
private theorem block_11380 : block 11380 = true := by decide +kernel
private theorem block_11381 : block 11381 = true := by decide +kernel

theorem checked_S812 (b : ℕ) (hl : 11368 ≤ b) (hh : b < 11382) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11368 ∨ b = 11369 ∨ b = 11370 ∨ b = 11371 ∨ b = 11372 ∨ b = 11373 ∨ b = 11374 ∨ b = 11375 ∨ b = 11376 ∨ b = 11377 ∨ b = 11378 ∨ b = 11379 ∨ b = 11380 ∨ b = 11381 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11368
  · exact block_11369
  · exact block_11370
  · exact block_11371
  · exact block_11372
  · exact block_11373
  · exact block_11374
  · exact block_11375
  · exact block_11376
  · exact block_11377
  · exact block_11378
  · exact block_11379
  · exact block_11380
  · exact block_11381

end BFAsymptotic.ExactNode.CachedNode22
