import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_460 : block 460 = true := by decide +kernel
private theorem block_461 : block 461 = true := by decide +kernel
private theorem block_462 : block 462 = true := by decide +kernel
private theorem block_463 : block 463 = true := by decide +kernel
private theorem block_464 : block 464 = true := by decide +kernel
private theorem block_465 : block 465 = true := by decide +kernel
private theorem block_466 : block 466 = true := by decide +kernel
private theorem block_467 : block 467 = true := by decide +kernel
private theorem block_468 : block 468 = true := by decide +kernel
private theorem block_469 : block 469 = true := by decide +kernel

theorem checked_S046 (b : ℕ) (hl : 460 ≤ b) (hh : b < 470) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 460 ∨ b = 461 ∨ b = 462 ∨ b = 463 ∨ b = 464 ∨ b = 465 ∨ b = 466 ∨ b = 467 ∨ b = 468 ∨ b = 469 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_460
  · exact block_461
  · exact block_462
  · exact block_463
  · exact block_464
  · exact block_465
  · exact block_466
  · exact block_467
  · exact block_468
  · exact block_469

end BFAsymptotic.ExactNode.CachedNode12
