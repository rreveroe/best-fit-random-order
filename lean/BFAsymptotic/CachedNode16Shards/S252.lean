import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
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

theorem checked_S252 (b : ℕ) (hl : 2268 ≤ b) (hh : b < 2277) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2268 ∨ b = 2269 ∨ b = 2270 ∨ b = 2271 ∨ b = 2272 ∨ b = 2273 ∨ b = 2274 ∨ b = 2275 ∨ b = 2276 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2268
  · exact block_2269
  · exact block_2270
  · exact block_2271
  · exact block_2272
  · exact block_2273
  · exact block_2274
  · exact block_2275
  · exact block_2276

end BFAsymptotic.ExactNode.CachedNode16
