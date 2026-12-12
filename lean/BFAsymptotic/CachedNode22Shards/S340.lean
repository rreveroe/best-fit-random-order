import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4760 : block 4760 = true := by decide +kernel
private theorem block_4761 : block 4761 = true := by decide +kernel
private theorem block_4762 : block 4762 = true := by decide +kernel
private theorem block_4763 : block 4763 = true := by decide +kernel
private theorem block_4764 : block 4764 = true := by decide +kernel
private theorem block_4765 : block 4765 = true := by decide +kernel
private theorem block_4766 : block 4766 = true := by decide +kernel
private theorem block_4767 : block 4767 = true := by decide +kernel
private theorem block_4768 : block 4768 = true := by decide +kernel
private theorem block_4769 : block 4769 = true := by decide +kernel
private theorem block_4770 : block 4770 = true := by decide +kernel
private theorem block_4771 : block 4771 = true := by decide +kernel
private theorem block_4772 : block 4772 = true := by decide +kernel
private theorem block_4773 : block 4773 = true := by decide +kernel

theorem checked_S340 (b : ℕ) (hl : 4760 ≤ b) (hh : b < 4774) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 4760 ∨ b = 4761 ∨ b = 4762 ∨ b = 4763 ∨ b = 4764 ∨ b = 4765 ∨ b = 4766 ∨ b = 4767 ∨ b = 4768 ∨ b = 4769 ∨ b = 4770 ∨ b = 4771 ∨ b = 4772 ∨ b = 4773 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4760
  · exact block_4761
  · exact block_4762
  · exact block_4763
  · exact block_4764
  · exact block_4765
  · exact block_4766
  · exact block_4767
  · exact block_4768
  · exact block_4769
  · exact block_4770
  · exact block_4771
  · exact block_4772
  · exact block_4773

end BFAsymptotic.ExactNode.CachedNode22
