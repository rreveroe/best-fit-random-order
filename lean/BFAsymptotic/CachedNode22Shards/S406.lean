import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5684 : block 5684 = true := by decide +kernel
private theorem block_5685 : block 5685 = true := by decide +kernel
private theorem block_5686 : block 5686 = true := by decide +kernel
private theorem block_5687 : block 5687 = true := by decide +kernel
private theorem block_5688 : block 5688 = true := by decide +kernel
private theorem block_5689 : block 5689 = true := by decide +kernel
private theorem block_5690 : block 5690 = true := by decide +kernel
private theorem block_5691 : block 5691 = true := by decide +kernel
private theorem block_5692 : block 5692 = true := by decide +kernel
private theorem block_5693 : block 5693 = true := by decide +kernel
private theorem block_5694 : block 5694 = true := by decide +kernel
private theorem block_5695 : block 5695 = true := by decide +kernel
private theorem block_5696 : block 5696 = true := by decide +kernel
private theorem block_5697 : block 5697 = true := by decide +kernel

theorem checked_S406 (b : ℕ) (hl : 5684 ≤ b) (hh : b < 5698) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5684 ∨ b = 5685 ∨ b = 5686 ∨ b = 5687 ∨ b = 5688 ∨ b = 5689 ∨ b = 5690 ∨ b = 5691 ∨ b = 5692 ∨ b = 5693 ∨ b = 5694 ∨ b = 5695 ∨ b = 5696 ∨ b = 5697 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5684
  · exact block_5685
  · exact block_5686
  · exact block_5687
  · exact block_5688
  · exact block_5689
  · exact block_5690
  · exact block_5691
  · exact block_5692
  · exact block_5693
  · exact block_5694
  · exact block_5695
  · exact block_5696
  · exact block_5697

end BFAsymptotic.ExactNode.CachedNode22
