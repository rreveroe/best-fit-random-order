import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3850 : block 3850 = true := by decide +kernel
private theorem block_3851 : block 3851 = true := by decide +kernel
private theorem block_3852 : block 3852 = true := by decide +kernel
private theorem block_3853 : block 3853 = true := by decide +kernel
private theorem block_3854 : block 3854 = true := by decide +kernel
private theorem block_3855 : block 3855 = true := by decide +kernel
private theorem block_3856 : block 3856 = true := by decide +kernel
private theorem block_3857 : block 3857 = true := by decide +kernel
private theorem block_3858 : block 3858 = true := by decide +kernel
private theorem block_3859 : block 3859 = true := by decide +kernel
private theorem block_3860 : block 3860 = true := by decide +kernel
private theorem block_3861 : block 3861 = true := by decide +kernel
private theorem block_3862 : block 3862 = true := by decide +kernel
private theorem block_3863 : block 3863 = true := by decide +kernel

theorem checked_S275 (b : ℕ) (hl : 3850 ≤ b) (hh : b < 3864) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3850 ∨ b = 3851 ∨ b = 3852 ∨ b = 3853 ∨ b = 3854 ∨ b = 3855 ∨ b = 3856 ∨ b = 3857 ∨ b = 3858 ∨ b = 3859 ∨ b = 3860 ∨ b = 3861 ∨ b = 3862 ∨ b = 3863 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3850
  · exact block_3851
  · exact block_3852
  · exact block_3853
  · exact block_3854
  · exact block_3855
  · exact block_3856
  · exact block_3857
  · exact block_3858
  · exact block_3859
  · exact block_3860
  · exact block_3861
  · exact block_3862
  · exact block_3863

end BFAsymptotic.ExactNode.CachedNode22
