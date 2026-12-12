import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5390 : block 5390 = true := by decide +kernel
private theorem block_5391 : block 5391 = true := by decide +kernel
private theorem block_5392 : block 5392 = true := by decide +kernel
private theorem block_5393 : block 5393 = true := by decide +kernel
private theorem block_5394 : block 5394 = true := by decide +kernel
private theorem block_5395 : block 5395 = true := by decide +kernel
private theorem block_5396 : block 5396 = true := by decide +kernel
private theorem block_5397 : block 5397 = true := by decide +kernel
private theorem block_5398 : block 5398 = true := by decide +kernel
private theorem block_5399 : block 5399 = true := by decide +kernel
private theorem block_5400 : block 5400 = true := by decide +kernel
private theorem block_5401 : block 5401 = true := by decide +kernel
private theorem block_5402 : block 5402 = true := by decide +kernel
private theorem block_5403 : block 5403 = true := by decide +kernel

theorem checked_S385 (b : ℕ) (hl : 5390 ≤ b) (hh : b < 5404) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5390 ∨ b = 5391 ∨ b = 5392 ∨ b = 5393 ∨ b = 5394 ∨ b = 5395 ∨ b = 5396 ∨ b = 5397 ∨ b = 5398 ∨ b = 5399 ∨ b = 5400 ∨ b = 5401 ∨ b = 5402 ∨ b = 5403 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5390
  · exact block_5391
  · exact block_5392
  · exact block_5393
  · exact block_5394
  · exact block_5395
  · exact block_5396
  · exact block_5397
  · exact block_5398
  · exact block_5399
  · exact block_5400
  · exact block_5401
  · exact block_5402
  · exact block_5403

end BFAsymptotic.ExactNode.CachedNode22
