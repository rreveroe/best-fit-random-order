import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_315 : block 315 = true := by decide +kernel
private theorem block_316 : block 316 = true := by decide +kernel
private theorem block_317 : block 317 = true := by decide +kernel
private theorem block_318 : block 318 = true := by decide +kernel
private theorem block_319 : block 319 = true := by decide +kernel
private theorem block_320 : block 320 = true := by decide +kernel
private theorem block_321 : block 321 = true := by decide +kernel
private theorem block_322 : block 322 = true := by decide +kernel
private theorem block_323 : block 323 = true := by decide +kernel

theorem checked_S035 (b : ℕ) (hl : 315 ≤ b) (hh : b < 324) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 315 ∨ b = 316 ∨ b = 317 ∨ b = 318 ∨ b = 319 ∨ b = 320 ∨ b = 321 ∨ b = 322 ∨ b = 323 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_315
  · exact block_316
  · exact block_317
  · exact block_318
  · exact block_319
  · exact block_320
  · exact block_321
  · exact block_322
  · exact block_323

end BFAsymptotic.ExactNode.CachedNode16
