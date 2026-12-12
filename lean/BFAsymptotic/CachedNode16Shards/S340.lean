import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3060 : block 3060 = true := by decide +kernel
private theorem block_3061 : block 3061 = true := by decide +kernel
private theorem block_3062 : block 3062 = true := by decide +kernel
private theorem block_3063 : block 3063 = true := by decide +kernel
private theorem block_3064 : block 3064 = true := by decide +kernel
private theorem block_3065 : block 3065 = true := by decide +kernel
private theorem block_3066 : block 3066 = true := by decide +kernel
private theorem block_3067 : block 3067 = true := by decide +kernel
private theorem block_3068 : block 3068 = true := by decide +kernel

theorem checked_S340 (b : ℕ) (hl : 3060 ≤ b) (hh : b < 3069) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3060 ∨ b = 3061 ∨ b = 3062 ∨ b = 3063 ∨ b = 3064 ∨ b = 3065 ∨ b = 3066 ∨ b = 3067 ∨ b = 3068 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3060
  · exact block_3061
  · exact block_3062
  · exact block_3063
  · exact block_3064
  · exact block_3065
  · exact block_3066
  · exact block_3067
  · exact block_3068

end BFAsymptotic.ExactNode.CachedNode16
