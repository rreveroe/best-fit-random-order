import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_510 : block 510 = true := by decide +kernel
private theorem block_511 : block 511 = true := by decide +kernel
private theorem block_512 : block 512 = true := by decide +kernel
private theorem block_513 : block 513 = true := by decide +kernel
private theorem block_514 : block 514 = true := by decide +kernel
private theorem block_515 : block 515 = true := by decide +kernel
private theorem block_516 : block 516 = true := by decide +kernel
private theorem block_517 : block 517 = true := by decide +kernel
private theorem block_518 : block 518 = true := by decide +kernel
private theorem block_519 : block 519 = true := by decide +kernel

theorem checked_S051 (b : ℕ) (hl : 510 ≤ b) (hh : b < 520) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 510 ∨ b = 511 ∨ b = 512 ∨ b = 513 ∨ b = 514 ∨ b = 515 ∨ b = 516 ∨ b = 517 ∨ b = 518 ∨ b = 519 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_510
  · exact block_511
  · exact block_512
  · exact block_513
  · exact block_514
  · exact block_515
  · exact block_516
  · exact block_517
  · exact block_518
  · exact block_519

end BFAsymptotic.ExactNode.CachedNode11
