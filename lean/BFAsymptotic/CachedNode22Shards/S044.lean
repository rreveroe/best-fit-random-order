import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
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
private theorem block_623 : block 623 = true := by decide +kernel
private theorem block_624 : block 624 = true := by decide +kernel
private theorem block_625 : block 625 = true := by decide +kernel
private theorem block_626 : block 626 = true := by decide +kernel
private theorem block_627 : block 627 = true := by decide +kernel
private theorem block_628 : block 628 = true := by decide +kernel
private theorem block_629 : block 629 = true := by decide +kernel

theorem checked_S044 (b : ℕ) (hl : 616 ≤ b) (hh : b < 630) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 616 ∨ b = 617 ∨ b = 618 ∨ b = 619 ∨ b = 620 ∨ b = 621 ∨ b = 622 ∨ b = 623 ∨ b = 624 ∨ b = 625 ∨ b = 626 ∨ b = 627 ∨ b = 628 ∨ b = 629 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_616
  · exact block_617
  · exact block_618
  · exact block_619
  · exact block_620
  · exact block_621
  · exact block_622
  · exact block_623
  · exact block_624
  · exact block_625
  · exact block_626
  · exact block_627
  · exact block_628
  · exact block_629

end BFAsymptotic.ExactNode.CachedNode22
