import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_414 : block 414 = true := by decide +kernel
private theorem block_415 : block 415 = true := by decide +kernel
private theorem block_416 : block 416 = true := by decide +kernel
private theorem block_417 : block 417 = true := by decide +kernel
private theorem block_418 : block 418 = true := by decide +kernel
private theorem block_419 : block 419 = true := by decide +kernel
private theorem block_420 : block 420 = true := by decide +kernel
private theorem block_421 : block 421 = true := by decide +kernel
private theorem block_422 : block 422 = true := by decide +kernel

theorem checked_S046 (b : ℕ) (hl : 414 ≤ b) (hh : b < 423) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 414 ∨ b = 415 ∨ b = 416 ∨ b = 417 ∨ b = 418 ∨ b = 419 ∨ b = 420 ∨ b = 421 ∨ b = 422 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_414
  · exact block_415
  · exact block_416
  · exact block_417
  · exact block_418
  · exact block_419
  · exact block_420
  · exact block_421
  · exact block_422

end BFAsymptotic.ExactNode.CachedNode16
