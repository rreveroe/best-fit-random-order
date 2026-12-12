import BFAsymptotic.CachedNode16Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode16
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_3339 : block 3339 = true := by decide +kernel
private theorem block_3340 : block 3340 = true := by decide +kernel
private theorem block_3341 : block 3341 = true := by decide +kernel
private theorem block_3342 : block 3342 = true := by decide +kernel
private theorem block_3343 : block 3343 = true := by decide +kernel
private theorem block_3344 : block 3344 = true := by decide +kernel
private theorem block_3345 : block 3345 = true := by decide +kernel
private theorem block_3346 : block 3346 = true := by decide +kernel
private theorem block_3347 : block 3347 = true := by decide +kernel

theorem checked_S371 (b : ℕ) (hl : 3339 ≤ b) (hh : b < 3348) : b < 4440 → block b = true := by
  intro hfinite
  have h : b = 3339 ∨ b = 3340 ∨ b = 3341 ∨ b = 3342 ∨ b = 3343 ∨ b = 3344 ∨ b = 3345 ∨ b = 3346 ∨ b = 3347 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_3339
  · exact block_3340
  · exact block_3341
  · exact block_3342
  · exact block_3343
  · exact block_3344
  · exact block_3345
  · exact block_3346
  · exact block_3347

end BFAsymptotic.ExactNode.CachedNode16
