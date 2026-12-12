import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_387 : block 387 = true := by decide +kernel
private theorem block_388 : block 388 = true := by decide +kernel
private theorem block_389 : block 389 = true := by decide +kernel
private theorem block_390 : block 390 = true := by decide +kernel
private theorem block_391 : block 391 = true := by decide +kernel
private theorem block_392 : block 392 = true := by decide +kernel
private theorem block_393 : block 393 = true := by decide +kernel
private theorem block_394 : block 394 = true := by decide +kernel
private theorem block_395 : block 395 = true := by decide +kernel

theorem checked_S043 (b : ℕ) (hl : 387 ≤ b) (hh : b < 396) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 387 ∨ b = 388 ∨ b = 389 ∨ b = 390 ∨ b = 391 ∨ b = 392 ∨ b = 393 ∨ b = 394 ∨ b = 395 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_387
  · exact block_388
  · exact block_389
  · exact block_390
  · exact block_391
  · exact block_392
  · exact block_393
  · exact block_394
  · exact block_395

end BFAsymptotic.ExactNode.CachedNode16
