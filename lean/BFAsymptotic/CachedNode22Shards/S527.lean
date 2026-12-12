import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7378 : block 7378 = true := by decide +kernel
private theorem block_7379 : block 7379 = true := by decide +kernel
private theorem block_7380 : block 7380 = true := by decide +kernel
private theorem block_7381 : block 7381 = true := by decide +kernel
private theorem block_7382 : block 7382 = true := by decide +kernel
private theorem block_7383 : block 7383 = true := by decide +kernel
private theorem block_7384 : block 7384 = true := by decide +kernel
private theorem block_7385 : block 7385 = true := by decide +kernel
private theorem block_7386 : block 7386 = true := by decide +kernel
private theorem block_7387 : block 7387 = true := by decide +kernel
private theorem block_7388 : block 7388 = true := by decide +kernel
private theorem block_7389 : block 7389 = true := by decide +kernel
private theorem block_7390 : block 7390 = true := by decide +kernel
private theorem block_7391 : block 7391 = true := by decide +kernel

theorem checked_S527 (b : ℕ) (hl : 7378 ≤ b) (hh : b < 7392) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7378 ∨ b = 7379 ∨ b = 7380 ∨ b = 7381 ∨ b = 7382 ∨ b = 7383 ∨ b = 7384 ∨ b = 7385 ∨ b = 7386 ∨ b = 7387 ∨ b = 7388 ∨ b = 7389 ∨ b = 7390 ∨ b = 7391 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7378
  · exact block_7379
  · exact block_7380
  · exact block_7381
  · exact block_7382
  · exact block_7383
  · exact block_7384
  · exact block_7385
  · exact block_7386
  · exact block_7387
  · exact block_7388
  · exact block_7389
  · exact block_7390
  · exact block_7391

end BFAsymptotic.ExactNode.CachedNode22
