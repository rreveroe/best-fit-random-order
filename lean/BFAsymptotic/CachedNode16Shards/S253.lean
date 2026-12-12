import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2277 : block 2277 = true := by decide +kernel
private theorem block_2278 : block 2278 = true := by decide +kernel
private theorem block_2279 : block 2279 = true := by decide +kernel
private theorem block_2280 : block 2280 = true := by decide +kernel
private theorem block_2281 : block 2281 = true := by decide +kernel
private theorem block_2282 : block 2282 = true := by decide +kernel
private theorem block_2283 : block 2283 = true := by decide +kernel
private theorem block_2284 : block 2284 = true := by decide +kernel
private theorem block_2285 : block 2285 = true := by decide +kernel

theorem checked_S253 (b : ℕ) (hl : 2277 ≤ b) (hh : b < 2286) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2277 ∨ b = 2278 ∨ b = 2279 ∨ b = 2280 ∨ b = 2281 ∨ b = 2282 ∨ b = 2283 ∨ b = 2284 ∨ b = 2285 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2277
  · exact block_2278
  · exact block_2279
  · exact block_2280
  · exact block_2281
  · exact block_2282
  · exact block_2283
  · exact block_2284
  · exact block_2285

end BFAsymptotic.ExactNode.CachedNode16
