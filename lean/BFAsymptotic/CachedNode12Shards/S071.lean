import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_710 : block 710 = true := by decide +kernel
private theorem block_711 : block 711 = true := by decide +kernel
private theorem block_712 : block 712 = true := by decide +kernel
private theorem block_713 : block 713 = true := by decide +kernel
private theorem block_714 : block 714 = true := by decide +kernel
private theorem block_715 : block 715 = true := by decide +kernel
private theorem block_716 : block 716 = true := by decide +kernel
private theorem block_717 : block 717 = true := by decide +kernel
private theorem block_718 : block 718 = true := by decide +kernel
private theorem block_719 : block 719 = true := by decide +kernel

theorem checked_S071 (b : ℕ) (hl : 710 ≤ b) (hh : b < 720) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 710 ∨ b = 711 ∨ b = 712 ∨ b = 713 ∨ b = 714 ∨ b = 715 ∨ b = 716 ∨ b = 717 ∨ b = 718 ∨ b = 719 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_710
  · exact block_711
  · exact block_712
  · exact block_713
  · exact block_714
  · exact block_715
  · exact block_716
  · exact block_717
  · exact block_718
  · exact block_719

end BFAsymptotic.ExactNode.CachedNode12
