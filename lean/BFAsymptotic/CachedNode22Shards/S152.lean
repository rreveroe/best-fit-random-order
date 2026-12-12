import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2128 : block 2128 = true := by decide +kernel
private theorem block_2129 : block 2129 = true := by decide +kernel
private theorem block_2130 : block 2130 = true := by decide +kernel
private theorem block_2131 : block 2131 = true := by decide +kernel
private theorem block_2132 : block 2132 = true := by decide +kernel
private theorem block_2133 : block 2133 = true := by decide +kernel
private theorem block_2134 : block 2134 = true := by decide +kernel
private theorem block_2135 : block 2135 = true := by decide +kernel
private theorem block_2136 : block 2136 = true := by decide +kernel
private theorem block_2137 : block 2137 = true := by decide +kernel
private theorem block_2138 : block 2138 = true := by decide +kernel
private theorem block_2139 : block 2139 = true := by decide +kernel
private theorem block_2140 : block 2140 = true := by decide +kernel
private theorem block_2141 : block 2141 = true := by decide +kernel

theorem checked_S152 (b : ℕ) (hl : 2128 ≤ b) (hh : b < 2142) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2128 ∨ b = 2129 ∨ b = 2130 ∨ b = 2131 ∨ b = 2132 ∨ b = 2133 ∨ b = 2134 ∨ b = 2135 ∨ b = 2136 ∨ b = 2137 ∨ b = 2138 ∨ b = 2139 ∨ b = 2140 ∨ b = 2141 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2128
  · exact block_2129
  · exact block_2130
  · exact block_2131
  · exact block_2132
  · exact block_2133
  · exact block_2134
  · exact block_2135
  · exact block_2136
  · exact block_2137
  · exact block_2138
  · exact block_2139
  · exact block_2140
  · exact block_2141

end BFAsymptotic.ExactNode.CachedNode22
