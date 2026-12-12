import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3924 : block 3924 = true := by decide +kernel
private theorem block_3925 : block 3925 = true := by decide +kernel
private theorem block_3926 : block 3926 = true := by decide +kernel
private theorem block_3927 : block 3927 = true := by decide +kernel
private theorem block_3928 : block 3928 = true := by decide +kernel
private theorem block_3929 : block 3929 = true := by decide +kernel
private theorem block_3930 : block 3930 = true := by decide +kernel
private theorem block_3931 : block 3931 = true := by decide +kernel
private theorem block_3932 : block 3932 = true := by decide +kernel

theorem checked_S436 (b : ℕ) (hl : 3924 ≤ b) (hh : b < 3933) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3924 ∨ b = 3925 ∨ b = 3926 ∨ b = 3927 ∨ b = 3928 ∨ b = 3929 ∨ b = 3930 ∨ b = 3931 ∨ b = 3932 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3924
  · exact block_3925
  · exact block_3926
  · exact block_3927
  · exact block_3928
  · exact block_3929
  · exact block_3930
  · exact block_3931
  · exact block_3932

end BFAsymptotic.ExactNode.CachedNode16
