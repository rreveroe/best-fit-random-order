import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3636 : block 3636 = true := by decide +kernel
private theorem block_3637 : block 3637 = true := by decide +kernel
private theorem block_3638 : block 3638 = true := by decide +kernel
private theorem block_3639 : block 3639 = true := by decide +kernel
private theorem block_3640 : block 3640 = true := by decide +kernel
private theorem block_3641 : block 3641 = true := by decide +kernel
private theorem block_3642 : block 3642 = true := by decide +kernel
private theorem block_3643 : block 3643 = true := by decide +kernel
private theorem block_3644 : block 3644 = true := by decide +kernel

theorem checked_S404 (b : ℕ) (hl : 3636 ≤ b) (hh : b < 3645) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3636 ∨ b = 3637 ∨ b = 3638 ∨ b = 3639 ∨ b = 3640 ∨ b = 3641 ∨ b = 3642 ∨ b = 3643 ∨ b = 3644 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3636
  · exact block_3637
  · exact block_3638
  · exact block_3639
  · exact block_3640
  · exact block_3641
  · exact block_3642
  · exact block_3643
  · exact block_3644

end BFAsymptotic.ExactNode.CachedNode16
