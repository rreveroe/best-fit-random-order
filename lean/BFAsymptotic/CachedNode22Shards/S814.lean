import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_11396 : block 11396 = true := by decide +kernel
private theorem block_11397 : block 11397 = true := by decide +kernel
private theorem block_11398 : block 11398 = true := by decide +kernel
private theorem block_11399 : block 11399 = true := by decide +kernel
private theorem block_11400 : block 11400 = true := by decide +kernel
private theorem block_11401 : block 11401 = true := by decide +kernel
private theorem block_11402 : block 11402 = true := by decide +kernel
private theorem block_11403 : block 11403 = true := by decide +kernel
private theorem block_11404 : block 11404 = true := by decide +kernel
private theorem block_11405 : block 11405 = true := by decide +kernel
private theorem block_11406 : block 11406 = true := by decide +kernel
private theorem block_11407 : block 11407 = true := by decide +kernel

theorem checked_S814 (b : ℕ) (hl : 11396 ≤ b) (hh : b < 11410) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 11396 ∨ b = 11397 ∨ b = 11398 ∨ b = 11399 ∨ b = 11400 ∨ b = 11401 ∨ b = 11402 ∨ b = 11403 ∨ b = 11404 ∨ b = 11405 ∨ b = 11406 ∨ b = 11407 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_11396
  · exact block_11397
  · exact block_11398
  · exact block_11399
  · exact block_11400
  · exact block_11401
  · exact block_11402
  · exact block_11403
  · exact block_11404
  · exact block_11405
  · exact block_11406
  · exact block_11407

end BFAsymptotic.ExactNode.CachedNode22
