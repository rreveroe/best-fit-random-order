import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2240 : block 2240 = true := by decide +kernel
private theorem block_2241 : block 2241 = true := by decide +kernel
private theorem block_2242 : block 2242 = true := by decide +kernel
private theorem block_2243 : block 2243 = true := by decide +kernel
private theorem block_2244 : block 2244 = true := by decide +kernel
private theorem block_2245 : block 2245 = true := by decide +kernel
private theorem block_2246 : block 2246 = true := by decide +kernel
private theorem block_2247 : block 2247 = true := by decide +kernel
private theorem block_2248 : block 2248 = true := by decide +kernel
private theorem block_2249 : block 2249 = true := by decide +kernel
private theorem block_2250 : block 2250 = true := by decide +kernel
private theorem block_2251 : block 2251 = true := by decide +kernel
private theorem block_2252 : block 2252 = true := by decide +kernel
private theorem block_2253 : block 2253 = true := by decide +kernel

theorem checked_S160 (b : ℕ) (hl : 2240 ≤ b) (hh : b < 2254) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2240 ∨ b = 2241 ∨ b = 2242 ∨ b = 2243 ∨ b = 2244 ∨ b = 2245 ∨ b = 2246 ∨ b = 2247 ∨ b = 2248 ∨ b = 2249 ∨ b = 2250 ∨ b = 2251 ∨ b = 2252 ∨ b = 2253 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2240
  · exact block_2241
  · exact block_2242
  · exact block_2243
  · exact block_2244
  · exact block_2245
  · exact block_2246
  · exact block_2247
  · exact block_2248
  · exact block_2249
  · exact block_2250
  · exact block_2251
  · exact block_2252
  · exact block_2253

end BFAsymptotic.ExactNode.CachedNode22
