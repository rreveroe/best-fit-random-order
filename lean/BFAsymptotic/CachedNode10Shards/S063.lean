import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_504 : block 504 = true := by decide +kernel
private theorem block_505 : block 505 = true := by decide +kernel
private theorem block_506 : block 506 = true := by decide +kernel
private theorem block_507 : block 507 = true := by decide +kernel
private theorem block_508 : block 508 = true := by decide +kernel
private theorem block_509 : block 509 = true := by decide +kernel
private theorem block_510 : block 510 = true := by decide +kernel
private theorem block_511 : block 511 = true := by decide +kernel

theorem checked_S063 (b : ℕ) (hl : 504 ≤ b) (hh : b < 512) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 504 ∨ b = 505 ∨ b = 506 ∨ b = 507 ∨ b = 508 ∨ b = 509 ∨ b = 510 ∨ b = 511 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_504
  · exact block_505
  · exact block_506
  · exact block_507
  · exact block_508
  · exact block_509
  · exact block_510
  · exact block_511

end BFAsymptotic.ExactNode.CachedNode10
