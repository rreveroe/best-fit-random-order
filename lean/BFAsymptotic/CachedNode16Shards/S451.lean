import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_4059 : block 4059 = true := by decide +kernel
private theorem block_4060 : block 4060 = true := by decide +kernel
private theorem block_4061 : block 4061 = true := by decide +kernel
private theorem block_4062 : block 4062 = true := by decide +kernel
private theorem block_4063 : block 4063 = true := by decide +kernel
private theorem block_4064 : block 4064 = true := by decide +kernel
private theorem block_4065 : block 4065 = true := by decide +kernel
private theorem block_4066 : block 4066 = true := by decide +kernel
private theorem block_4067 : block 4067 = true := by decide +kernel

theorem checked_S451 (b : ℕ) (hl : 4059 ≤ b) (hh : b < 4068) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 4059 ∨ b = 4060 ∨ b = 4061 ∨ b = 4062 ∨ b = 4063 ∨ b = 4064 ∨ b = 4065 ∨ b = 4066 ∨ b = 4067 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_4059
  · exact block_4060
  · exact block_4061
  · exact block_4062
  · exact block_4063
  · exact block_4064
  · exact block_4065
  · exact block_4066
  · exact block_4067

end BFAsymptotic.ExactNode.CachedNode16
