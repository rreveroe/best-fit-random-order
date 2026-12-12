import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10360 : block 10360 = true := by decide +kernel
private theorem block_10361 : block 10361 = true := by decide +kernel
private theorem block_10362 : block 10362 = true := by decide +kernel
private theorem block_10363 : block 10363 = true := by decide +kernel
private theorem block_10364 : block 10364 = true := by decide +kernel
private theorem block_10365 : block 10365 = true := by decide +kernel
private theorem block_10366 : block 10366 = true := by decide +kernel
private theorem block_10367 : block 10367 = true := by decide +kernel
private theorem block_10368 : block 10368 = true := by decide +kernel
private theorem block_10369 : block 10369 = true := by decide +kernel
private theorem block_10370 : block 10370 = true := by decide +kernel
private theorem block_10371 : block 10371 = true := by decide +kernel
private theorem block_10372 : block 10372 = true := by decide +kernel
private theorem block_10373 : block 10373 = true := by decide +kernel

theorem checked_S740 (b : ℕ) (hl : 10360 ≤ b) (hh : b < 10374) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10360 ∨ b = 10361 ∨ b = 10362 ∨ b = 10363 ∨ b = 10364 ∨ b = 10365 ∨ b = 10366 ∨ b = 10367 ∨ b = 10368 ∨ b = 10369 ∨ b = 10370 ∨ b = 10371 ∨ b = 10372 ∨ b = 10373 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10360
  · exact block_10361
  · exact block_10362
  · exact block_10363
  · exact block_10364
  · exact block_10365
  · exact block_10366
  · exact block_10367
  · exact block_10368
  · exact block_10369
  · exact block_10370
  · exact block_10371
  · exact block_10372
  · exact block_10373

end BFAsymptotic.ExactNode.CachedNode22
