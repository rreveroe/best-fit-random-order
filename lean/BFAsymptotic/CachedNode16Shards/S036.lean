import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_324 : block 324 = true := by decide +kernel
private theorem block_325 : block 325 = true := by decide +kernel
private theorem block_326 : block 326 = true := by decide +kernel
private theorem block_327 : block 327 = true := by decide +kernel
private theorem block_328 : block 328 = true := by decide +kernel
private theorem block_329 : block 329 = true := by decide +kernel
private theorem block_330 : block 330 = true := by decide +kernel
private theorem block_331 : block 331 = true := by decide +kernel
private theorem block_332 : block 332 = true := by decide +kernel

theorem checked_S036 (b : ℕ) (hl : 324 ≤ b) (hh : b < 333) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 324 ∨ b = 325 ∨ b = 326 ∨ b = 327 ∨ b = 328 ∨ b = 329 ∨ b = 330 ∨ b = 331 ∨ b = 332 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_324
  · exact block_325
  · exact block_326
  · exact block_327
  · exact block_328
  · exact block_329
  · exact block_330
  · exact block_331
  · exact block_332

end BFAsymptotic.ExactNode.CachedNode16
