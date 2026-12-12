import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7840 : block 7840 = true := by decide +kernel
private theorem block_7841 : block 7841 = true := by decide +kernel
private theorem block_7842 : block 7842 = true := by decide +kernel
private theorem block_7843 : block 7843 = true := by decide +kernel
private theorem block_7844 : block 7844 = true := by decide +kernel
private theorem block_7845 : block 7845 = true := by decide +kernel
private theorem block_7846 : block 7846 = true := by decide +kernel
private theorem block_7847 : block 7847 = true := by decide +kernel
private theorem block_7848 : block 7848 = true := by decide +kernel
private theorem block_7849 : block 7849 = true := by decide +kernel
private theorem block_7850 : block 7850 = true := by decide +kernel
private theorem block_7851 : block 7851 = true := by decide +kernel
private theorem block_7852 : block 7852 = true := by decide +kernel
private theorem block_7853 : block 7853 = true := by decide +kernel

theorem checked_S560 (b : ℕ) (hl : 7840 ≤ b) (hh : b < 7854) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7840 ∨ b = 7841 ∨ b = 7842 ∨ b = 7843 ∨ b = 7844 ∨ b = 7845 ∨ b = 7846 ∨ b = 7847 ∨ b = 7848 ∨ b = 7849 ∨ b = 7850 ∨ b = 7851 ∨ b = 7852 ∨ b = 7853 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7840
  · exact block_7841
  · exact block_7842
  · exact block_7843
  · exact block_7844
  · exact block_7845
  · exact block_7846
  · exact block_7847
  · exact block_7848
  · exact block_7849
  · exact block_7850
  · exact block_7851
  · exact block_7852
  · exact block_7853

end BFAsymptotic.ExactNode.CachedNode22
