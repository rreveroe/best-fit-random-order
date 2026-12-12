import BFAsymptotic.CachedNode12Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode12
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_330 : block 330 = true := by decide +kernel
private theorem block_331 : block 331 = true := by decide +kernel
private theorem block_332 : block 332 = true := by decide +kernel
private theorem block_333 : block 333 = true := by decide +kernel
private theorem block_334 : block 334 = true := by decide +kernel
private theorem block_335 : block 335 = true := by decide +kernel
private theorem block_336 : block 336 = true := by decide +kernel
private theorem block_337 : block 337 = true := by decide +kernel
private theorem block_338 : block 338 = true := by decide +kernel
private theorem block_339 : block 339 = true := by decide +kernel

theorem checked_S033 (b : ℕ) (hl : 330 ≤ b) (hh : b < 340) : b < 1905 → block b = true := by
  intro hfinite
  have h : b = 330 ∨ b = 331 ∨ b = 332 ∨ b = 333 ∨ b = 334 ∨ b = 335 ∨ b = 336 ∨ b = 337 ∨ b = 338 ∨ b = 339 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_330
  · exact block_331
  · exact block_332
  · exact block_333
  · exact block_334
  · exact block_335
  · exact block_336
  · exact block_337
  · exact block_338
  · exact block_339

end BFAsymptotic.ExactNode.CachedNode12
