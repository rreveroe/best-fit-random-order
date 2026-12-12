import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3834 : block 3834 = true := by decide +kernel
private theorem block_3835 : block 3835 = true := by decide +kernel
private theorem block_3836 : block 3836 = true := by decide +kernel
private theorem block_3837 : block 3837 = true := by decide +kernel
private theorem block_3838 : block 3838 = true := by decide +kernel
private theorem block_3839 : block 3839 = true := by decide +kernel
private theorem block_3840 : block 3840 = true := by decide +kernel
private theorem block_3841 : block 3841 = true := by decide +kernel
private theorem block_3842 : block 3842 = true := by decide +kernel

theorem checked_S426 (b : ℕ) (hl : 3834 ≤ b) (hh : b < 3843) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3834 ∨ b = 3835 ∨ b = 3836 ∨ b = 3837 ∨ b = 3838 ∨ b = 3839 ∨ b = 3840 ∨ b = 3841 ∨ b = 3842 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3834
  · exact block_3835
  · exact block_3836
  · exact block_3837
  · exact block_3838
  · exact block_3839
  · exact block_3840
  · exact block_3841
  · exact block_3842

end BFAsymptotic.ExactNode.CachedNode16
