import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2115 : block 2115 = true := by decide +kernel
private theorem block_2116 : block 2116 = true := by decide +kernel
private theorem block_2117 : block 2117 = true := by decide +kernel
private theorem block_2118 : block 2118 = true := by decide +kernel
private theorem block_2119 : block 2119 = true := by decide +kernel
private theorem block_2120 : block 2120 = true := by decide +kernel
private theorem block_2121 : block 2121 = true := by decide +kernel
private theorem block_2122 : block 2122 = true := by decide +kernel
private theorem block_2123 : block 2123 = true := by decide +kernel

theorem checked_S235 (b : ℕ) (hl : 2115 ≤ b) (hh : b < 2124) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2115 ∨ b = 2116 ∨ b = 2117 ∨ b = 2118 ∨ b = 2119 ∨ b = 2120 ∨ b = 2121 ∨ b = 2122 ∨ b = 2123 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2115
  · exact block_2116
  · exact block_2117
  · exact block_2118
  · exact block_2119
  · exact block_2120
  · exact block_2121
  · exact block_2122
  · exact block_2123

end BFAsymptotic.ExactNode.CachedNode16
