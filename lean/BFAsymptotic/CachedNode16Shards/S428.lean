import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3852 : block 3852 = true := by decide +kernel
private theorem block_3853 : block 3853 = true := by decide +kernel
private theorem block_3854 : block 3854 = true := by decide +kernel
private theorem block_3855 : block 3855 = true := by decide +kernel
private theorem block_3856 : block 3856 = true := by decide +kernel
private theorem block_3857 : block 3857 = true := by decide +kernel
private theorem block_3858 : block 3858 = true := by decide +kernel
private theorem block_3859 : block 3859 = true := by decide +kernel
private theorem block_3860 : block 3860 = true := by decide +kernel

theorem checked_S428 (b : ℕ) (hl : 3852 ≤ b) (hh : b < 3861) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3852 ∨ b = 3853 ∨ b = 3854 ∨ b = 3855 ∨ b = 3856 ∨ b = 3857 ∨ b = 3858 ∨ b = 3859 ∨ b = 3860 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3852
  · exact block_3853
  · exact block_3854
  · exact block_3855
  · exact block_3856
  · exact block_3857
  · exact block_3858
  · exact block_3859
  · exact block_3860

end BFAsymptotic.ExactNode.CachedNode16
