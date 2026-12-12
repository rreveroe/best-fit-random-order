import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2170 : block 2170 = true := by decide +kernel
private theorem block_2171 : block 2171 = true := by decide +kernel
private theorem block_2172 : block 2172 = true := by decide +kernel
private theorem block_2173 : block 2173 = true := by decide +kernel
private theorem block_2174 : block 2174 = true := by decide +kernel
private theorem block_2175 : block 2175 = true := by decide +kernel
private theorem block_2176 : block 2176 = true := by decide +kernel
private theorem block_2177 : block 2177 = true := by decide +kernel
private theorem block_2178 : block 2178 = true := by decide +kernel
private theorem block_2179 : block 2179 = true := by decide +kernel
private theorem block_2180 : block 2180 = true := by decide +kernel
private theorem block_2181 : block 2181 = true := by decide +kernel
private theorem block_2182 : block 2182 = true := by decide +kernel
private theorem block_2183 : block 2183 = true := by decide +kernel

theorem checked_S155 (b : ℕ) (hl : 2170 ≤ b) (hh : b < 2184) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2170 ∨ b = 2171 ∨ b = 2172 ∨ b = 2173 ∨ b = 2174 ∨ b = 2175 ∨ b = 2176 ∨ b = 2177 ∨ b = 2178 ∨ b = 2179 ∨ b = 2180 ∨ b = 2181 ∨ b = 2182 ∨ b = 2183 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2170
  · exact block_2171
  · exact block_2172
  · exact block_2173
  · exact block_2174
  · exact block_2175
  · exact block_2176
  · exact block_2177
  · exact block_2178
  · exact block_2179
  · exact block_2180
  · exact block_2181
  · exact block_2182
  · exact block_2183

end BFAsymptotic.ExactNode.CachedNode22
