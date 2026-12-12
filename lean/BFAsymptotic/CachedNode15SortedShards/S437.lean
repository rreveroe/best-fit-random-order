import BFAsymptotic.CachedNode15SortedShards.Base

namespace BFAsymptotic.ExactNode.CachedNode15Sorted
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3059 : block 3059 = true := by decide +kernel
private theorem block_3060 : block 3060 = true := by decide +kernel
private theorem block_3061 : block 3061 = true := by decide +kernel
private theorem block_3062 : block 3062 = true := by decide +kernel
private theorem block_3063 : block 3063 = true := by decide +kernel
private theorem block_3064 : block 3064 = true := by decide +kernel
private theorem block_3065 : block 3065 = true := by decide +kernel

theorem checked_S437 (b : ℕ) (hl : 3059 ≤ b) (hh : b < 3066) : b < 3670 → block b = true := by
  intro hfinite
  have h : b = 3059 ∨ b = 3060 ∨ b = 3061 ∨ b = 3062 ∨ b = 3063 ∨ b = 3064 ∨ b = 3065 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3059
  · exact block_3060
  · exact block_3061
  · exact block_3062
  · exact block_3063
  · exact block_3064
  · exact block_3065

end BFAsymptotic.ExactNode.CachedNode15Sorted
