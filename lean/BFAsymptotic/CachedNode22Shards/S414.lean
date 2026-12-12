import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5796 : block 5796 = true := by decide +kernel
private theorem block_5797 : block 5797 = true := by decide +kernel
private theorem block_5798 : block 5798 = true := by decide +kernel
private theorem block_5799 : block 5799 = true := by decide +kernel
private theorem block_5800 : block 5800 = true := by decide +kernel
private theorem block_5801 : block 5801 = true := by decide +kernel
private theorem block_5802 : block 5802 = true := by decide +kernel
private theorem block_5803 : block 5803 = true := by decide +kernel
private theorem block_5804 : block 5804 = true := by decide +kernel
private theorem block_5805 : block 5805 = true := by decide +kernel
private theorem block_5806 : block 5806 = true := by decide +kernel
private theorem block_5807 : block 5807 = true := by decide +kernel
private theorem block_5808 : block 5808 = true := by decide +kernel
private theorem block_5809 : block 5809 = true := by decide +kernel

theorem checked_S414 (b : ℕ) (hl : 5796 ≤ b) (hh : b < 5810) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5796 ∨ b = 5797 ∨ b = 5798 ∨ b = 5799 ∨ b = 5800 ∨ b = 5801 ∨ b = 5802 ∨ b = 5803 ∨ b = 5804 ∨ b = 5805 ∨ b = 5806 ∨ b = 5807 ∨ b = 5808 ∨ b = 5809 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5796
  · exact block_5797
  · exact block_5798
  · exact block_5799
  · exact block_5800
  · exact block_5801
  · exact block_5802
  · exact block_5803
  · exact block_5804
  · exact block_5805
  · exact block_5806
  · exact block_5807
  · exact block_5808
  · exact block_5809

end BFAsymptotic.ExactNode.CachedNode22
