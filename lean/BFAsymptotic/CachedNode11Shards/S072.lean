import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_720 : block 720 = true := by decide +kernel
private theorem block_721 : block 721 = true := by decide +kernel
private theorem block_722 : block 722 = true := by decide +kernel
private theorem block_723 : block 723 = true := by decide +kernel
private theorem block_724 : block 724 = true := by decide +kernel
private theorem block_725 : block 725 = true := by decide +kernel
private theorem block_726 : block 726 = true := by decide +kernel
private theorem block_727 : block 727 = true := by decide +kernel
private theorem block_728 : block 728 = true := by decide +kernel
private theorem block_729 : block 729 = true := by decide +kernel

theorem checked_S072 (b : ℕ) (hl : 720 ≤ b) (hh : b < 730) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 720 ∨ b = 721 ∨ b = 722 ∨ b = 723 ∨ b = 724 ∨ b = 725 ∨ b = 726 ∨ b = 727 ∨ b = 728 ∨ b = 729 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_720
  · exact block_721
  · exact block_722
  · exact block_723
  · exact block_724
  · exact block_725
  · exact block_726
  · exact block_727
  · exact block_728
  · exact block_729

end BFAsymptotic.ExactNode.CachedNode11
