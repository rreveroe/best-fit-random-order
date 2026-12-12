import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_10626 : block 10626 = true := by decide +kernel
private theorem block_10627 : block 10627 = true := by decide +kernel
private theorem block_10628 : block 10628 = true := by decide +kernel
private theorem block_10629 : block 10629 = true := by decide +kernel
private theorem block_10630 : block 10630 = true := by decide +kernel
private theorem block_10631 : block 10631 = true := by decide +kernel
private theorem block_10632 : block 10632 = true := by decide +kernel
private theorem block_10633 : block 10633 = true := by decide +kernel
private theorem block_10634 : block 10634 = true := by decide +kernel
private theorem block_10635 : block 10635 = true := by decide +kernel
private theorem block_10636 : block 10636 = true := by decide +kernel
private theorem block_10637 : block 10637 = true := by decide +kernel
private theorem block_10638 : block 10638 = true := by decide +kernel
private theorem block_10639 : block 10639 = true := by decide +kernel

theorem checked_S759 (b : ℕ) (hl : 10626 ≤ b) (hh : b < 10640) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 10626 ∨ b = 10627 ∨ b = 10628 ∨ b = 10629 ∨ b = 10630 ∨ b = 10631 ∨ b = 10632 ∨ b = 10633 ∨ b = 10634 ∨ b = 10635 ∨ b = 10636 ∨ b = 10637 ∨ b = 10638 ∨ b = 10639 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_10626
  · exact block_10627
  · exact block_10628
  · exact block_10629
  · exact block_10630
  · exact block_10631
  · exact block_10632
  · exact block_10633
  · exact block_10634
  · exact block_10635
  · exact block_10636
  · exact block_10637
  · exact block_10638
  · exact block_10639

end BFAsymptotic.ExactNode.CachedNode22
