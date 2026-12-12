import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4438 : block 4438 = true := by decide +kernel
private theorem block_4439 : block 4439 = true := by decide +kernel
private theorem block_4440 : block 4440 = true := by decide +kernel
private theorem block_4441 : block 4441 = true := by decide +kernel
private theorem block_4442 : block 4442 = true := by decide +kernel
private theorem block_4443 : block 4443 = true := by decide +kernel
private theorem block_4444 : block 4444 = true := by decide +kernel
private theorem block_4445 : block 4445 = true := by decide +kernel
private theorem block_4446 : block 4446 = true := by decide +kernel
private theorem block_4447 : block 4447 = true := by decide +kernel
private theorem block_4448 : block 4448 = true := by decide +kernel
private theorem block_4449 : block 4449 = true := by decide +kernel
private theorem block_4450 : block 4450 = true := by decide +kernel
private theorem block_4451 : block 4451 = true := by decide +kernel

theorem checked_S317 (b : ℕ) (hl : 4438 ≤ b) (hh : b < 4452) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4438 ∨ b = 4439 ∨ b = 4440 ∨ b = 4441 ∨ b = 4442 ∨ b = 4443 ∨ b = 4444 ∨ b = 4445 ∨ b = 4446 ∨ b = 4447 ∨ b = 4448 ∨ b = 4449 ∨ b = 4450 ∨ b = 4451 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4438
  · exact block_4439
  · exact block_4440
  · exact block_4441
  · exact block_4442
  · exact block_4443
  · exact block_4444
  · exact block_4445
  · exact block_4446
  · exact block_4447
  · exact block_4448
  · exact block_4449
  · exact block_4450
  · exact block_4451

end BFAsymptotic.ExactNode.CachedNode22
