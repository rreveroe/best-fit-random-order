import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_390 : block 390 = true := by decide +kernel
private theorem block_391 : block 391 = true := by decide +kernel
private theorem block_392 : block 392 = true := by decide +kernel
private theorem block_393 : block 393 = true := by decide +kernel
private theorem block_394 : block 394 = true := by decide +kernel
private theorem block_395 : block 395 = true := by decide +kernel
private theorem block_396 : block 396 = true := by decide +kernel
private theorem block_397 : block 397 = true := by decide +kernel
private theorem block_398 : block 398 = true := by decide +kernel
private theorem block_399 : block 399 = true := by decide +kernel

theorem checked_S039 (b : ℕ) (hl : 390 ≤ b) (hh : b < 400) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 390 ∨ b = 391 ∨ b = 392 ∨ b = 393 ∨ b = 394 ∨ b = 395 ∨ b = 396 ∨ b = 397 ∨ b = 398 ∨ b = 399 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_390
  · exact block_391
  · exact block_392
  · exact block_393
  · exact block_394
  · exact block_395
  · exact block_396
  · exact block_397
  · exact block_398
  · exact block_399

end BFAsymptotic.ExactNode.CachedNode12
