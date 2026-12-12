import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_513 : block 513 = true := by decide +kernel
private theorem block_514 : block 514 = true := by decide +kernel
private theorem block_515 : block 515 = true := by decide +kernel
private theorem block_516 : block 516 = true := by decide +kernel
private theorem block_517 : block 517 = true := by decide +kernel
private theorem block_518 : block 518 = true := by decide +kernel
private theorem block_519 : block 519 = true := by decide +kernel
private theorem block_520 : block 520 = true := by decide +kernel
private theorem block_521 : block 521 = true := by decide +kernel

theorem checked_S057 (b : ℕ) (hl : 513 ≤ b) (hh : b < 522) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 513 ∨ b = 514 ∨ b = 515 ∨ b = 516 ∨ b = 517 ∨ b = 518 ∨ b = 519 ∨ b = 520 ∨ b = 521 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_513
  · exact block_514
  · exact block_515
  · exact block_516
  · exact block_517
  · exact block_518
  · exact block_519
  · exact block_520
  · exact block_521

end BFAsymptotic.ExactNode.CachedNode16
