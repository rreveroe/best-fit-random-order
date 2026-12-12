import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3330 : block 3330 = true := by decide +kernel
private theorem block_3331 : block 3331 = true := by decide +kernel
private theorem block_3332 : block 3332 = true := by decide +kernel
private theorem block_3333 : block 3333 = true := by decide +kernel
private theorem block_3334 : block 3334 = true := by decide +kernel
private theorem block_3335 : block 3335 = true := by decide +kernel
private theorem block_3336 : block 3336 = true := by decide +kernel
private theorem block_3337 : block 3337 = true := by decide +kernel
private theorem block_3338 : block 3338 = true := by decide +kernel

theorem checked_S370 (b : ℕ) (hl : 3330 ≤ b) (hh : b < 3339) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3330 ∨ b = 3331 ∨ b = 3332 ∨ b = 3333 ∨ b = 3334 ∨ b = 3335 ∨ b = 3336 ∨ b = 3337 ∨ b = 3338 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3330
  · exact block_3331
  · exact block_3332
  · exact block_3333
  · exact block_3334
  · exact block_3335
  · exact block_3336
  · exact block_3337
  · exact block_3338

end BFAsymptotic.ExactNode.CachedNode16
