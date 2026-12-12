import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_2286 : block 2286 = true := by decide +kernel
private theorem block_2287 : block 2287 = true := by decide +kernel
private theorem block_2288 : block 2288 = true := by decide +kernel
private theorem block_2289 : block 2289 = true := by decide +kernel
private theorem block_2290 : block 2290 = true := by decide +kernel
private theorem block_2291 : block 2291 = true := by decide +kernel
private theorem block_2292 : block 2292 = true := by decide +kernel
private theorem block_2293 : block 2293 = true := by decide +kernel
private theorem block_2294 : block 2294 = true := by decide +kernel

theorem checked_S254 (b : ℕ) (hl : 2286 ≤ b) (hh : b < 2295) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 2286 ∨ b = 2287 ∨ b = 2288 ∨ b = 2289 ∨ b = 2290 ∨ b = 2291 ∨ b = 2292 ∨ b = 2293 ∨ b = 2294 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_2286
  · exact block_2287
  · exact block_2288
  · exact block_2289
  · exact block_2290
  · exact block_2291
  · exact block_2292
  · exact block_2293
  · exact block_2294

end BFAsymptotic.ExactNode.CachedNode16
