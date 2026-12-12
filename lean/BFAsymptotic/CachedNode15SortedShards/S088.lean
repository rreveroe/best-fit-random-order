import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_616 : block 616 = true := by decide +kernel
private theorem block_617 : block 617 = true := by decide +kernel
private theorem block_618 : block 618 = true := by decide +kernel
private theorem block_619 : block 619 = true := by decide +kernel
private theorem block_620 : block 620 = true := by decide +kernel
private theorem block_621 : block 621 = true := by decide +kernel
private theorem block_622 : block 622 = true := by decide +kernel

theorem checked_S088 (b : ℕ) (hl : 616 ≤ b) (hh : b < 623) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 616 ∨ b = 617 ∨ b = 618 ∨ b = 619 ∨ b = 620 ∨ b = 621 ∨ b = 622 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_616
  · exact block_617
  · exact block_618
  · exact block_619
  · exact block_620
  · exact block_621
  · exact block_622

end BFAsymptotic.ExactNode.CachedNode15Sorted
