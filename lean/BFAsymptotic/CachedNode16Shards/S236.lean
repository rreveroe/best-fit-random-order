import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2124 : block 2124 = true := by decide +kernel
private theorem block_2125 : block 2125 = true := by decide +kernel
private theorem block_2126 : block 2126 = true := by decide +kernel
private theorem block_2127 : block 2127 = true := by decide +kernel
private theorem block_2128 : block 2128 = true := by decide +kernel
private theorem block_2129 : block 2129 = true := by decide +kernel
private theorem block_2130 : block 2130 = true := by decide +kernel
private theorem block_2131 : block 2131 = true := by decide +kernel
private theorem block_2132 : block 2132 = true := by decide +kernel

theorem checked_S236 (b : ℕ) (hl : 2124 ≤ b) (hh : b < 2133) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2124 ∨ b = 2125 ∨ b = 2126 ∨ b = 2127 ∨ b = 2128 ∨ b = 2129 ∨ b = 2130 ∨ b = 2131 ∨ b = 2132 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2124
  · exact block_2125
  · exact block_2126
  · exact block_2127
  · exact block_2128
  · exact block_2129
  · exact block_2130
  · exact block_2131
  · exact block_2132

end BFAsymptotic.ExactNode.CachedNode16
