import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2178 : block 2178 = true := by decide +kernel
private theorem block_2179 : block 2179 = true := by decide +kernel
private theorem block_2180 : block 2180 = true := by decide +kernel
private theorem block_2181 : block 2181 = true := by decide +kernel
private theorem block_2182 : block 2182 = true := by decide +kernel
private theorem block_2183 : block 2183 = true := by decide +kernel
private theorem block_2184 : block 2184 = true := by decide +kernel
private theorem block_2185 : block 2185 = true := by decide +kernel
private theorem block_2186 : block 2186 = true := by decide +kernel

theorem checked_S242 (b : ℕ) (hl : 2178 ≤ b) (hh : b < 2187) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2178 ∨ b = 2179 ∨ b = 2180 ∨ b = 2181 ∨ b = 2182 ∨ b = 2183 ∨ b = 2184 ∨ b = 2185 ∨ b = 2186 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2178
  · exact block_2179
  · exact block_2180
  · exact block_2181
  · exact block_2182
  · exact block_2183
  · exact block_2184
  · exact block_2185
  · exact block_2186

end BFAsymptotic.ExactNode.CachedNode16
