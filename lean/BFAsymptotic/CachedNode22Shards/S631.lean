import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8834 : block 8834 = true := by decide +kernel
private theorem block_8835 : block 8835 = true := by decide +kernel
private theorem block_8836 : block 8836 = true := by decide +kernel
private theorem block_8837 : block 8837 = true := by decide +kernel
private theorem block_8838 : block 8838 = true := by decide +kernel
private theorem block_8839 : block 8839 = true := by decide +kernel
private theorem block_8840 : block 8840 = true := by decide +kernel
private theorem block_8841 : block 8841 = true := by decide +kernel
private theorem block_8842 : block 8842 = true := by decide +kernel
private theorem block_8843 : block 8843 = true := by decide +kernel
private theorem block_8844 : block 8844 = true := by decide +kernel
private theorem block_8845 : block 8845 = true := by decide +kernel
private theorem block_8846 : block 8846 = true := by decide +kernel
private theorem block_8847 : block 8847 = true := by decide +kernel

theorem checked_S631 (b : ℕ) (hl : 8834 ≤ b) (hh : b < 8848) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8834 ∨ b = 8835 ∨ b = 8836 ∨ b = 8837 ∨ b = 8838 ∨ b = 8839 ∨ b = 8840 ∨ b = 8841 ∨ b = 8842 ∨ b = 8843 ∨ b = 8844 ∨ b = 8845 ∨ b = 8846 ∨ b = 8847 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8834
  · exact block_8835
  · exact block_8836
  · exact block_8837
  · exact block_8838
  · exact block_8839
  · exact block_8840
  · exact block_8841
  · exact block_8842
  · exact block_8843
  · exact block_8844
  · exact block_8845
  · exact block_8846
  · exact block_8847

end BFAsymptotic.ExactNode.CachedNode22
