import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_459 : block 459 = true := by decide +kernel
private theorem block_460 : block 460 = true := by decide +kernel
private theorem block_461 : block 461 = true := by decide +kernel
private theorem block_462 : block 462 = true := by decide +kernel
private theorem block_463 : block 463 = true := by decide +kernel
private theorem block_464 : block 464 = true := by decide +kernel
private theorem block_465 : block 465 = true := by decide +kernel
private theorem block_466 : block 466 = true := by decide +kernel
private theorem block_467 : block 467 = true := by decide +kernel

theorem checked_S051 (b : ℕ) (hl : 459 ≤ b) (hh : b < 468) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 459 ∨ b = 460 ∨ b = 461 ∨ b = 462 ∨ b = 463 ∨ b = 464 ∨ b = 465 ∨ b = 466 ∨ b = 467 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_459
  · exact block_460
  · exact block_461
  · exact block_462
  · exact block_463
  · exact block_464
  · exact block_465
  · exact block_466
  · exact block_467

end BFAsymptotic.ExactNode.CachedNode16
