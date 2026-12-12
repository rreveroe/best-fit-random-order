import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_612 : block 612 = true := by decide +kernel
private theorem block_613 : block 613 = true := by decide +kernel
private theorem block_614 : block 614 = true := by decide +kernel
private theorem block_615 : block 615 = true := by decide +kernel
private theorem block_616 : block 616 = true := by decide +kernel
private theorem block_617 : block 617 = true := by decide +kernel
private theorem block_618 : block 618 = true := by decide +kernel
private theorem block_619 : block 619 = true := by decide +kernel
private theorem block_620 : block 620 = true := by decide +kernel

theorem checked_S068 (b : ℕ) (hl : 612 ≤ b) (hh : b < 621) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 612 ∨ b = 613 ∨ b = 614 ∨ b = 615 ∨ b = 616 ∨ b = 617 ∨ b = 618 ∨ b = 619 ∨ b = 620 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_612
  · exact block_613
  · exact block_614
  · exact block_615
  · exact block_616
  · exact block_617
  · exact block_618
  · exact block_619
  · exact block_620

end BFAsymptotic.ExactNode.CachedNode16
