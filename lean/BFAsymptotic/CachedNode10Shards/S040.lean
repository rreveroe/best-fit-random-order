import BFAsymptotic.CachedNode10Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode10
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_320 : block 320 = true := by decide +kernel
private theorem block_321 : block 321 = true := by decide +kernel
private theorem block_322 : block 322 = true := by decide +kernel
private theorem block_323 : block 323 = true := by decide +kernel
private theorem block_324 : block 324 = true := by decide +kernel
private theorem block_325 : block 325 = true := by decide +kernel
private theorem block_326 : block 326 = true := by decide +kernel
private theorem block_327 : block 327 = true := by decide +kernel

theorem checked_S040 (b : ℕ) (hl : 320 ≤ b) (hh : b < 328) : b < 1120 → block b = true := by
  intro hfinite
  have h : b = 320 ∨ b = 321 ∨ b = 322 ∨ b = 323 ∨ b = 324 ∨ b = 325 ∨ b = 326 ∨ b = 327 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_320
  · exact block_321
  · exact block_322
  · exact block_323
  · exact block_324
  · exact block_325
  · exact block_326
  · exact block_327

end BFAsymptotic.ExactNode.CachedNode10
