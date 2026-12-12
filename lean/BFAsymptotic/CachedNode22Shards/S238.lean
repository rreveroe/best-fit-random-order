import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3332 : block 3332 = true := by decide +kernel
private theorem block_3333 : block 3333 = true := by decide +kernel
private theorem block_3334 : block 3334 = true := by decide +kernel
private theorem block_3335 : block 3335 = true := by decide +kernel
private theorem block_3336 : block 3336 = true := by decide +kernel
private theorem block_3337 : block 3337 = true := by decide +kernel
private theorem block_3338 : block 3338 = true := by decide +kernel
private theorem block_3339 : block 3339 = true := by decide +kernel
private theorem block_3340 : block 3340 = true := by decide +kernel
private theorem block_3341 : block 3341 = true := by decide +kernel
private theorem block_3342 : block 3342 = true := by decide +kernel
private theorem block_3343 : block 3343 = true := by decide +kernel
private theorem block_3344 : block 3344 = true := by decide +kernel
private theorem block_3345 : block 3345 = true := by decide +kernel

theorem checked_S238 (b : ℕ) (hl : 3332 ≤ b) (hh : b < 3346) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 3332 ∨ b = 3333 ∨ b = 3334 ∨ b = 3335 ∨ b = 3336 ∨ b = 3337 ∨ b = 3338 ∨ b = 3339 ∨ b = 3340 ∨ b = 3341 ∨ b = 3342 ∨ b = 3343 ∨ b = 3344 ∨ b = 3345 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3332
  · exact block_3333
  · exact block_3334
  · exact block_3335
  · exact block_3336
  · exact block_3337
  · exact block_3338
  · exact block_3339
  · exact block_3340
  · exact block_3341
  · exact block_3342
  · exact block_3343
  · exact block_3344
  · exact block_3345

end BFAsymptotic.ExactNode.CachedNode22
