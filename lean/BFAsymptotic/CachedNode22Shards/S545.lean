import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7630 : block 7630 = true := by decide +kernel
private theorem block_7631 : block 7631 = true := by decide +kernel
private theorem block_7632 : block 7632 = true := by decide +kernel
private theorem block_7633 : block 7633 = true := by decide +kernel
private theorem block_7634 : block 7634 = true := by decide +kernel
private theorem block_7635 : block 7635 = true := by decide +kernel
private theorem block_7636 : block 7636 = true := by decide +kernel
private theorem block_7637 : block 7637 = true := by decide +kernel
private theorem block_7638 : block 7638 = true := by decide +kernel
private theorem block_7639 : block 7639 = true := by decide +kernel
private theorem block_7640 : block 7640 = true := by decide +kernel
private theorem block_7641 : block 7641 = true := by decide +kernel
private theorem block_7642 : block 7642 = true := by decide +kernel
private theorem block_7643 : block 7643 = true := by decide +kernel

theorem checked_S545 (b : ℕ) (hl : 7630 ≤ b) (hh : b < 7644) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7630 ∨ b = 7631 ∨ b = 7632 ∨ b = 7633 ∨ b = 7634 ∨ b = 7635 ∨ b = 7636 ∨ b = 7637 ∨ b = 7638 ∨ b = 7639 ∨ b = 7640 ∨ b = 7641 ∨ b = 7642 ∨ b = 7643 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7630
  · exact block_7631
  · exact block_7632
  · exact block_7633
  · exact block_7634
  · exact block_7635
  · exact block_7636
  · exact block_7637
  · exact block_7638
  · exact block_7639
  · exact block_7640
  · exact block_7641
  · exact block_7642
  · exact block_7643

end BFAsymptotic.ExactNode.CachedNode22
