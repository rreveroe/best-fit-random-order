import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3094 : block 3094 = true := by decide +kernel
private theorem block_3095 : block 3095 = true := by decide +kernel
private theorem block_3096 : block 3096 = true := by decide +kernel
private theorem block_3097 : block 3097 = true := by decide +kernel
private theorem block_3098 : block 3098 = true := by decide +kernel
private theorem block_3099 : block 3099 = true := by decide +kernel
private theorem block_3100 : block 3100 = true := by decide +kernel

theorem checked_S442 (b : ℕ) (hl : 3094 ≤ b) (hh : b < 3101) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3094 ∨ b = 3095 ∨ b = 3096 ∨ b = 3097 ∨ b = 3098 ∨ b = 3099 ∨ b = 3100 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3094
  · exact block_3095
  · exact block_3096
  · exact block_3097
  · exact block_3098
  · exact block_3099
  · exact block_3100

end BFAsymptotic.ExactNode.CachedNode15Sorted
