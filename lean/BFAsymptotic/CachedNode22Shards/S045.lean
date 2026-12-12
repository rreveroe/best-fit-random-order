import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_630 : block 630 = true := by decide +kernel
private theorem block_631 : block 631 = true := by decide +kernel
private theorem block_632 : block 632 = true := by decide +kernel
private theorem block_633 : block 633 = true := by decide +kernel
private theorem block_634 : block 634 = true := by decide +kernel
private theorem block_635 : block 635 = true := by decide +kernel
private theorem block_636 : block 636 = true := by decide +kernel
private theorem block_637 : block 637 = true := by decide +kernel
private theorem block_638 : block 638 = true := by decide +kernel
private theorem block_639 : block 639 = true := by decide +kernel
private theorem block_640 : block 640 = true := by decide +kernel
private theorem block_641 : block 641 = true := by decide +kernel
private theorem block_642 : block 642 = true := by decide +kernel
private theorem block_643 : block 643 = true := by decide +kernel

theorem checked_S045 (b : ℕ) (hl : 630 ≤ b) (hh : b < 644) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 630 ∨ b = 631 ∨ b = 632 ∨ b = 633 ∨ b = 634 ∨ b = 635 ∨ b = 636 ∨ b = 637 ∨ b = 638 ∨ b = 639 ∨ b = 640 ∨ b = 641 ∨ b = 642 ∨ b = 643 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_630
  · exact block_631
  · exact block_632
  · exact block_633
  · exact block_634
  · exact block_635
  · exact block_636
  · exact block_637
  · exact block_638
  · exact block_639
  · exact block_640
  · exact block_641
  · exact block_642
  · exact block_643

end BFAsymptotic.ExactNode.CachedNode22
