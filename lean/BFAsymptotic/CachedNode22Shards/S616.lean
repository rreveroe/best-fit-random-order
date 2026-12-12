import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8624 : block 8624 = true := by decide +kernel
private theorem block_8625 : block 8625 = true := by decide +kernel
private theorem block_8626 : block 8626 = true := by decide +kernel
private theorem block_8627 : block 8627 = true := by decide +kernel
private theorem block_8628 : block 8628 = true := by decide +kernel
private theorem block_8629 : block 8629 = true := by decide +kernel
private theorem block_8630 : block 8630 = true := by decide +kernel
private theorem block_8631 : block 8631 = true := by decide +kernel
private theorem block_8632 : block 8632 = true := by decide +kernel
private theorem block_8633 : block 8633 = true := by decide +kernel
private theorem block_8634 : block 8634 = true := by decide +kernel
private theorem block_8635 : block 8635 = true := by decide +kernel
private theorem block_8636 : block 8636 = true := by decide +kernel
private theorem block_8637 : block 8637 = true := by decide +kernel

theorem checked_S616 (b : ℕ) (hl : 8624 ≤ b) (hh : b < 8638) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8624 ∨ b = 8625 ∨ b = 8626 ∨ b = 8627 ∨ b = 8628 ∨ b = 8629 ∨ b = 8630 ∨ b = 8631 ∨ b = 8632 ∨ b = 8633 ∨ b = 8634 ∨ b = 8635 ∨ b = 8636 ∨ b = 8637 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8624
  · exact block_8625
  · exact block_8626
  · exact block_8627
  · exact block_8628
  · exact block_8629
  · exact block_8630
  · exact block_8631
  · exact block_8632
  · exact block_8633
  · exact block_8634
  · exact block_8635
  · exact block_8636
  · exact block_8637

end BFAsymptotic.ExactNode.CachedNode22
