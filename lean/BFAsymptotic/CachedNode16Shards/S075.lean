import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_675 : block 675 = true := by decide +kernel
private theorem block_676 : block 676 = true := by decide +kernel
private theorem block_677 : block 677 = true := by decide +kernel
private theorem block_678 : block 678 = true := by decide +kernel
private theorem block_679 : block 679 = true := by decide +kernel
private theorem block_680 : block 680 = true := by decide +kernel
private theorem block_681 : block 681 = true := by decide +kernel
private theorem block_682 : block 682 = true := by decide +kernel
private theorem block_683 : block 683 = true := by decide +kernel

theorem checked_S075 (b : ℕ) (hl : 675 ≤ b) (hh : b < 684) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 675 ∨ b = 676 ∨ b = 677 ∨ b = 678 ∨ b = 679 ∨ b = 680 ∨ b = 681 ∨ b = 682 ∨ b = 683 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_675
  · exact block_676
  · exact block_677
  · exact block_678
  · exact block_679
  · exact block_680
  · exact block_681
  · exact block_682
  · exact block_683

end BFAsymptotic.ExactNode.CachedNode16
