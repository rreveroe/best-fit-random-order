import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3735 : block 3735 = true := by decide +kernel
private theorem block_3736 : block 3736 = true := by decide +kernel
private theorem block_3737 : block 3737 = true := by decide +kernel
private theorem block_3738 : block 3738 = true := by decide +kernel
private theorem block_3739 : block 3739 = true := by decide +kernel
private theorem block_3740 : block 3740 = true := by decide +kernel
private theorem block_3741 : block 3741 = true := by decide +kernel
private theorem block_3742 : block 3742 = true := by decide +kernel
private theorem block_3743 : block 3743 = true := by decide +kernel

theorem checked_S415 (b : ℕ) (hl : 3735 ≤ b) (hh : b < 3744) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3735 ∨ b = 3736 ∨ b = 3737 ∨ b = 3738 ∨ b = 3739 ∨ b = 3740 ∨ b = 3741 ∨ b = 3742 ∨ b = 3743 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3735
  · exact block_3736
  · exact block_3737
  · exact block_3738
  · exact block_3739
  · exact block_3740
  · exact block_3741
  · exact block_3742
  · exact block_3743

end BFAsymptotic.ExactNode.CachedNode16
