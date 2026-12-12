import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3318 : block 3318 = true := by decide +kernel
private theorem block_3319 : block 3319 = true := by decide +kernel
private theorem block_3320 : block 3320 = true := by decide +kernel
private theorem block_3321 : block 3321 = true := by decide +kernel
private theorem block_3322 : block 3322 = true := by decide +kernel
private theorem block_3323 : block 3323 = true := by decide +kernel
private theorem block_3324 : block 3324 = true := by decide +kernel
private theorem block_3325 : block 3325 = true := by decide +kernel
private theorem block_3326 : block 3326 = true := by decide +kernel
private theorem block_3327 : block 3327 = true := by decide +kernel
private theorem block_3328 : block 3328 = true := by decide +kernel
private theorem block_3329 : block 3329 = true := by decide +kernel
private theorem block_3330 : block 3330 = true := by decide +kernel
private theorem block_3331 : block 3331 = true := by decide +kernel

theorem checked_S237 (b : ℕ) (hl : 3318 ≤ b) (hh : b < 3332) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3318 ∨ b = 3319 ∨ b = 3320 ∨ b = 3321 ∨ b = 3322 ∨ b = 3323 ∨ b = 3324 ∨ b = 3325 ∨ b = 3326 ∨ b = 3327 ∨ b = 3328 ∨ b = 3329 ∨ b = 3330 ∨ b = 3331 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3318
  · exact block_3319
  · exact block_3320
  · exact block_3321
  · exact block_3322
  · exact block_3323
  · exact block_3324
  · exact block_3325
  · exact block_3326
  · exact block_3327
  · exact block_3328
  · exact block_3329
  · exact block_3330
  · exact block_3331

end BFAsymptotic.ExactNode.CachedNode22
