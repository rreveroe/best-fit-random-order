import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2268 : block 2268 = true := by decide +kernel
private theorem block_2269 : block 2269 = true := by decide +kernel
private theorem block_2270 : block 2270 = true := by decide +kernel
private theorem block_2271 : block 2271 = true := by decide +kernel
private theorem block_2272 : block 2272 = true := by decide +kernel
private theorem block_2273 : block 2273 = true := by decide +kernel
private theorem block_2274 : block 2274 = true := by decide +kernel
private theorem block_2275 : block 2275 = true := by decide +kernel
private theorem block_2276 : block 2276 = true := by decide +kernel
private theorem block_2277 : block 2277 = true := by decide +kernel
private theorem block_2278 : block 2278 = true := by decide +kernel
private theorem block_2279 : block 2279 = true := by decide +kernel
private theorem block_2280 : block 2280 = true := by decide +kernel
private theorem block_2281 : block 2281 = true := by decide +kernel

theorem checked_S162 (b : ℕ) (hl : 2268 ≤ b) (hh : b < 2282) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 2268 ∨ b = 2269 ∨ b = 2270 ∨ b = 2271 ∨ b = 2272 ∨ b = 2273 ∨ b = 2274 ∨ b = 2275 ∨ b = 2276 ∨ b = 2277 ∨ b = 2278 ∨ b = 2279 ∨ b = 2280 ∨ b = 2281 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2268
  · exact block_2269
  · exact block_2270
  · exact block_2271
  · exact block_2272
  · exact block_2273
  · exact block_2274
  · exact block_2275
  · exact block_2276
  · exact block_2277
  · exact block_2278
  · exact block_2279
  · exact block_2280
  · exact block_2281

end BFAsymptotic.ExactNode.CachedNode22
