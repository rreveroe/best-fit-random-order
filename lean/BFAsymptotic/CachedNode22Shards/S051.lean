import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_714 : block 714 = true := by decide +kernel
private theorem block_715 : block 715 = true := by decide +kernel
private theorem block_716 : block 716 = true := by decide +kernel
private theorem block_717 : block 717 = true := by decide +kernel
private theorem block_718 : block 718 = true := by decide +kernel
private theorem block_719 : block 719 = true := by decide +kernel
private theorem block_720 : block 720 = true := by decide +kernel
private theorem block_721 : block 721 = true := by decide +kernel
private theorem block_722 : block 722 = true := by decide +kernel
private theorem block_723 : block 723 = true := by decide +kernel
private theorem block_724 : block 724 = true := by decide +kernel
private theorem block_725 : block 725 = true := by decide +kernel
private theorem block_726 : block 726 = true := by decide +kernel
private theorem block_727 : block 727 = true := by decide +kernel

theorem checked_S051 (b : ℕ) (hl : 714 ≤ b) (hh : b < 728) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 714 ∨ b = 715 ∨ b = 716 ∨ b = 717 ∨ b = 718 ∨ b = 719 ∨ b = 720 ∨ b = 721 ∨ b = 722 ∨ b = 723 ∨ b = 724 ∨ b = 725 ∨ b = 726 ∨ b = 727 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_714
  · exact block_715
  · exact block_716
  · exact block_717
  · exact block_718
  · exact block_719
  · exact block_720
  · exact block_721
  · exact block_722
  · exact block_723
  · exact block_724
  · exact block_725
  · exact block_726
  · exact block_727

end BFAsymptotic.ExactNode.CachedNode22
