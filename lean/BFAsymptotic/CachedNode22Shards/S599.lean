import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8386 : block 8386 = true := by decide +kernel
private theorem block_8387 : block 8387 = true := by decide +kernel
private theorem block_8388 : block 8388 = true := by decide +kernel
private theorem block_8389 : block 8389 = true := by decide +kernel
private theorem block_8390 : block 8390 = true := by decide +kernel
private theorem block_8391 : block 8391 = true := by decide +kernel
private theorem block_8392 : block 8392 = true := by decide +kernel
private theorem block_8393 : block 8393 = true := by decide +kernel
private theorem block_8394 : block 8394 = true := by decide +kernel
private theorem block_8395 : block 8395 = true := by decide +kernel
private theorem block_8396 : block 8396 = true := by decide +kernel
private theorem block_8397 : block 8397 = true := by decide +kernel
private theorem block_8398 : block 8398 = true := by decide +kernel
private theorem block_8399 : block 8399 = true := by decide +kernel

theorem checked_S599 (b : ℕ) (hl : 8386 ≤ b) (hh : b < 8400) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8386 ∨ b = 8387 ∨ b = 8388 ∨ b = 8389 ∨ b = 8390 ∨ b = 8391 ∨ b = 8392 ∨ b = 8393 ∨ b = 8394 ∨ b = 8395 ∨ b = 8396 ∨ b = 8397 ∨ b = 8398 ∨ b = 8399 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8386
  · exact block_8387
  · exact block_8388
  · exact block_8389
  · exact block_8390
  · exact block_8391
  · exact block_8392
  · exact block_8393
  · exact block_8394
  · exact block_8395
  · exact block_8396
  · exact block_8397
  · exact block_8398
  · exact block_8399

end BFAsymptotic.ExactNode.CachedNode22
