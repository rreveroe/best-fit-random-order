import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_6832 : block 6832 = true := by decide +kernel
private theorem block_6833 : block 6833 = true := by decide +kernel
private theorem block_6834 : block 6834 = true := by decide +kernel
private theorem block_6835 : block 6835 = true := by decide +kernel
private theorem block_6836 : block 6836 = true := by decide +kernel
private theorem block_6837 : block 6837 = true := by decide +kernel
private theorem block_6838 : block 6838 = true := by decide +kernel
private theorem block_6839 : block 6839 = true := by decide +kernel
private theorem block_6840 : block 6840 = true := by decide +kernel
private theorem block_6841 : block 6841 = true := by decide +kernel
private theorem block_6842 : block 6842 = true := by decide +kernel
private theorem block_6843 : block 6843 = true := by decide +kernel
private theorem block_6844 : block 6844 = true := by decide +kernel
private theorem block_6845 : block 6845 = true := by decide +kernel

theorem checked_S488 (b : ℕ) (hl : 6832 ≤ b) (hh : b < 6846) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 6832 ∨ b = 6833 ∨ b = 6834 ∨ b = 6835 ∨ b = 6836 ∨ b = 6837 ∨ b = 6838 ∨ b = 6839 ∨ b = 6840 ∨ b = 6841 ∨ b = 6842 ∨ b = 6843 ∨ b = 6844 ∨ b = 6845 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_6832
  · exact block_6833
  · exact block_6834
  · exact block_6835
  · exact block_6836
  · exact block_6837
  · exact block_6838
  · exact block_6839
  · exact block_6840
  · exact block_6841
  · exact block_6842
  · exact block_6843
  · exact block_6844
  · exact block_6845

end BFAsymptotic.ExactNode.CachedNode22
