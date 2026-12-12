import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5838 : block 5838 = true := by decide +kernel
private theorem block_5839 : block 5839 = true := by decide +kernel
private theorem block_5840 : block 5840 = true := by decide +kernel
private theorem block_5841 : block 5841 = true := by decide +kernel
private theorem block_5842 : block 5842 = true := by decide +kernel
private theorem block_5843 : block 5843 = true := by decide +kernel
private theorem block_5844 : block 5844 = true := by decide +kernel
private theorem block_5845 : block 5845 = true := by decide +kernel
private theorem block_5846 : block 5846 = true := by decide +kernel
private theorem block_5847 : block 5847 = true := by decide +kernel
private theorem block_5848 : block 5848 = true := by decide +kernel
private theorem block_5849 : block 5849 = true := by decide +kernel
private theorem block_5850 : block 5850 = true := by decide +kernel
private theorem block_5851 : block 5851 = true := by decide +kernel

theorem checked_S417 (b : ℕ) (hl : 5838 ≤ b) (hh : b < 5852) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5838 ∨ b = 5839 ∨ b = 5840 ∨ b = 5841 ∨ b = 5842 ∨ b = 5843 ∨ b = 5844 ∨ b = 5845 ∨ b = 5846 ∨ b = 5847 ∨ b = 5848 ∨ b = 5849 ∨ b = 5850 ∨ b = 5851 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5838
  · exact block_5839
  · exact block_5840
  · exact block_5841
  · exact block_5842
  · exact block_5843
  · exact block_5844
  · exact block_5845
  · exact block_5846
  · exact block_5847
  · exact block_5848
  · exact block_5849
  · exact block_5850
  · exact block_5851

end BFAsymptotic.ExactNode.CachedNode22
