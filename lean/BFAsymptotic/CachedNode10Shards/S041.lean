import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_328 : block 328 = true := by decide +kernel
private theorem block_329 : block 329 = true := by decide +kernel
private theorem block_330 : block 330 = true := by decide +kernel
private theorem block_331 : block 331 = true := by decide +kernel
private theorem block_332 : block 332 = true := by decide +kernel
private theorem block_333 : block 333 = true := by decide +kernel
private theorem block_334 : block 334 = true := by decide +kernel
private theorem block_335 : block 335 = true := by decide +kernel

theorem checked_S041 (b : ℕ) (hl : 328 ≤ b) (hh : b < 336) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 328 ∨ b = 329 ∨ b = 330 ∨ b = 331 ∨ b = 332 ∨ b = 333 ∨ b = 334 ∨ b = 335 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_328
  · exact block_329
  · exact block_330
  · exact block_331
  · exact block_332
  · exact block_333
  · exact block_334
  · exact block_335

end BFAsymptotic.ExactNode.CachedNode10
