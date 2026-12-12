import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_621 : block 621 = true := by decide +kernel
private theorem block_622 : block 622 = true := by decide +kernel
private theorem block_623 : block 623 = true := by decide +kernel
private theorem block_624 : block 624 = true := by decide +kernel
private theorem block_625 : block 625 = true := by decide +kernel
private theorem block_626 : block 626 = true := by decide +kernel
private theorem block_627 : block 627 = true := by decide +kernel
private theorem block_628 : block 628 = true := by decide +kernel
private theorem block_629 : block 629 = true := by decide +kernel

theorem checked_S069 (b : ℕ) (hl : 621 ≤ b) (hh : b < 630) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 621 ∨ b = 622 ∨ b = 623 ∨ b = 624 ∨ b = 625 ∨ b = 626 ∨ b = 627 ∨ b = 628 ∨ b = 629 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_621
  · exact block_622
  · exact block_623
  · exact block_624
  · exact block_625
  · exact block_626
  · exact block_627
  · exact block_628
  · exact block_629

end BFAsymptotic.ExactNode.CachedNode16
