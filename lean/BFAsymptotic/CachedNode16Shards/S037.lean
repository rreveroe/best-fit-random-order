import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_333 : block 333 = true := by decide +kernel
private theorem block_334 : block 334 = true := by decide +kernel
private theorem block_335 : block 335 = true := by decide +kernel
private theorem block_336 : block 336 = true := by decide +kernel
private theorem block_337 : block 337 = true := by decide +kernel
private theorem block_338 : block 338 = true := by decide +kernel
private theorem block_339 : block 339 = true := by decide +kernel
private theorem block_340 : block 340 = true := by decide +kernel
private theorem block_341 : block 341 = true := by decide +kernel

theorem checked_S037 (b : ℕ) (hl : 333 ≤ b) (hh : b < 342) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 333 ∨ b = 334 ∨ b = 335 ∨ b = 336 ∨ b = 337 ∨ b = 338 ∨ b = 339 ∨ b = 340 ∨ b = 341 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_333
  · exact block_334
  · exact block_335
  · exact block_336
  · exact block_337
  · exact block_338
  · exact block_339
  · exact block_340
  · exact block_341

end BFAsymptotic.ExactNode.CachedNode16
