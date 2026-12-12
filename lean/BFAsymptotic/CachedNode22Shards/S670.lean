import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9380 : block 9380 = true := by decide +kernel
private theorem block_9381 : block 9381 = true := by decide +kernel
private theorem block_9382 : block 9382 = true := by decide +kernel
private theorem block_9383 : block 9383 = true := by decide +kernel
private theorem block_9384 : block 9384 = true := by decide +kernel
private theorem block_9385 : block 9385 = true := by decide +kernel
private theorem block_9386 : block 9386 = true := by decide +kernel
private theorem block_9387 : block 9387 = true := by decide +kernel
private theorem block_9388 : block 9388 = true := by decide +kernel
private theorem block_9389 : block 9389 = true := by decide +kernel
private theorem block_9390 : block 9390 = true := by decide +kernel
private theorem block_9391 : block 9391 = true := by decide +kernel
private theorem block_9392 : block 9392 = true := by decide +kernel
private theorem block_9393 : block 9393 = true := by decide +kernel

theorem checked_S670 (b : ℕ) (hl : 9380 ≤ b) (hh : b < 9394) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9380 ∨ b = 9381 ∨ b = 9382 ∨ b = 9383 ∨ b = 9384 ∨ b = 9385 ∨ b = 9386 ∨ b = 9387 ∨ b = 9388 ∨ b = 9389 ∨ b = 9390 ∨ b = 9391 ∨ b = 9392 ∨ b = 9393 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9380
  · exact block_9381
  · exact block_9382
  · exact block_9383
  · exact block_9384
  · exact block_9385
  · exact block_9386
  · exact block_9387
  · exact block_9388
  · exact block_9389
  · exact block_9390
  · exact block_9391
  · exact block_9392
  · exact block_9393

end BFAsymptotic.ExactNode.CachedNode22
