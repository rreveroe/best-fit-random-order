import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_456 : block 456 = true := by decide +kernel
private theorem block_457 : block 457 = true := by decide +kernel
private theorem block_458 : block 458 = true := by decide +kernel
private theorem block_459 : block 459 = true := by decide +kernel
private theorem block_460 : block 460 = true := by decide +kernel
private theorem block_461 : block 461 = true := by decide +kernel
private theorem block_462 : block 462 = true := by decide +kernel
private theorem block_463 : block 463 = true := by decide +kernel

theorem checked_S057 (b : ℕ) (hl : 456 ≤ b) (hh : b < 464) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 456 ∨ b = 457 ∨ b = 458 ∨ b = 459 ∨ b = 460 ∨ b = 461 ∨ b = 462 ∨ b = 463 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_456
  · exact block_457
  · exact block_458
  · exact block_459
  · exact block_460
  · exact block_461
  · exact block_462
  · exact block_463

end BFAsymptotic.ExactNode.CachedNode10
