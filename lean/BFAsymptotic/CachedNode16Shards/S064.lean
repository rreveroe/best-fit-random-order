import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_576 : block 576 = true := by decide +kernel
private theorem block_577 : block 577 = true := by decide +kernel
private theorem block_578 : block 578 = true := by decide +kernel
private theorem block_579 : block 579 = true := by decide +kernel
private theorem block_580 : block 580 = true := by decide +kernel
private theorem block_581 : block 581 = true := by decide +kernel
private theorem block_582 : block 582 = true := by decide +kernel
private theorem block_583 : block 583 = true := by decide +kernel
private theorem block_584 : block 584 = true := by decide +kernel

theorem checked_S064 (b : ℕ) (hl : 576 ≤ b) (hh : b < 585) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 576 ∨ b = 577 ∨ b = 578 ∨ b = 579 ∨ b = 580 ∨ b = 581 ∨ b = 582 ∨ b = 583 ∨ b = 584 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_576
  · exact block_577
  · exact block_578
  · exact block_579
  · exact block_580
  · exact block_581
  · exact block_582
  · exact block_583
  · exact block_584

end BFAsymptotic.ExactNode.CachedNode16
