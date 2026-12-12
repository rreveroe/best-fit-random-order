import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_816 : block 816 = true := by decide +kernel
private theorem block_817 : block 817 = true := by decide +kernel
private theorem block_818 : block 818 = true := by decide +kernel
private theorem block_819 : block 819 = true := by decide +kernel
private theorem block_820 : block 820 = true := by decide +kernel
private theorem block_821 : block 821 = true := by decide +kernel
private theorem block_822 : block 822 = true := by decide +kernel
private theorem block_823 : block 823 = true := by decide +kernel

theorem checked_S102 (b : ℕ) (hl : 816 ≤ b) (hh : b < 824) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 816 ∨ b = 817 ∨ b = 818 ∨ b = 819 ∨ b = 820 ∨ b = 821 ∨ b = 822 ∨ b = 823 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_816
  · exact block_817
  · exact block_818
  · exact block_819
  · exact block_820
  · exact block_821
  · exact block_822
  · exact block_823

end BFAsymptotic.ExactNode.CachedNode10
