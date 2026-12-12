import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3321 : block 3321 = true := by decide +kernel
private theorem block_3322 : block 3322 = true := by decide +kernel
private theorem block_3323 : block 3323 = true := by decide +kernel
private theorem block_3324 : block 3324 = true := by decide +kernel
private theorem block_3325 : block 3325 = true := by decide +kernel
private theorem block_3326 : block 3326 = true := by decide +kernel
private theorem block_3327 : block 3327 = true := by decide +kernel
private theorem block_3328 : block 3328 = true := by decide +kernel
private theorem block_3329 : block 3329 = true := by decide +kernel

theorem checked_S369 (b : ℕ) (hl : 3321 ≤ b) (hh : b < 3330) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3321 ∨ b = 3322 ∨ b = 3323 ∨ b = 3324 ∨ b = 3325 ∨ b = 3326 ∨ b = 3327 ∨ b = 3328 ∨ b = 3329 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3321
  · exact block_3322
  · exact block_3323
  · exact block_3324
  · exact block_3325
  · exact block_3326
  · exact block_3327
  · exact block_3328
  · exact block_3329

end BFAsymptotic.ExactNode.CachedNode16
