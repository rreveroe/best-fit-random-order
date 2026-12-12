import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7854 : block 7854 = true := by decide +kernel
private theorem block_7855 : block 7855 = true := by decide +kernel
private theorem block_7856 : block 7856 = true := by decide +kernel
private theorem block_7857 : block 7857 = true := by decide +kernel
private theorem block_7858 : block 7858 = true := by decide +kernel
private theorem block_7859 : block 7859 = true := by decide +kernel
private theorem block_7860 : block 7860 = true := by decide +kernel
private theorem block_7861 : block 7861 = true := by decide +kernel
private theorem block_7862 : block 7862 = true := by decide +kernel
private theorem block_7863 : block 7863 = true := by decide +kernel
private theorem block_7864 : block 7864 = true := by decide +kernel
private theorem block_7865 : block 7865 = true := by decide +kernel
private theorem block_7866 : block 7866 = true := by decide +kernel
private theorem block_7867 : block 7867 = true := by decide +kernel

theorem checked_S561 (b : ℕ) (hl : 7854 ≤ b) (hh : b < 7868) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7854 ∨ b = 7855 ∨ b = 7856 ∨ b = 7857 ∨ b = 7858 ∨ b = 7859 ∨ b = 7860 ∨ b = 7861 ∨ b = 7862 ∨ b = 7863 ∨ b = 7864 ∨ b = 7865 ∨ b = 7866 ∨ b = 7867 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7854
  · exact block_7855
  · exact block_7856
  · exact block_7857
  · exact block_7858
  · exact block_7859
  · exact block_7860
  · exact block_7861
  · exact block_7862
  · exact block_7863
  · exact block_7864
  · exact block_7865
  · exact block_7866
  · exact block_7867

end BFAsymptotic.ExactNode.CachedNode22
