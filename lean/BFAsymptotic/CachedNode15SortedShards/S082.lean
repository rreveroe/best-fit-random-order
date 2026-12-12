import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_574 : block 574 = true := by decide +kernel
private theorem block_575 : block 575 = true := by decide +kernel
private theorem block_576 : block 576 = true := by decide +kernel
private theorem block_577 : block 577 = true := by decide +kernel
private theorem block_578 : block 578 = true := by decide +kernel
private theorem block_579 : block 579 = true := by decide +kernel
private theorem block_580 : block 580 = true := by decide +kernel

theorem checked_S082 (b : ℕ) (hl : 574 ≤ b) (hh : b < 581) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 574 ∨ b = 575 ∨ b = 576 ∨ b = 577 ∨ b = 578 ∨ b = 579 ∨ b = 580 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_574
  · exact block_575
  · exact block_576
  · exact block_577
  · exact block_578
  · exact block_579
  · exact block_580

end BFAsymptotic.ExactNode.CachedNode15Sorted
