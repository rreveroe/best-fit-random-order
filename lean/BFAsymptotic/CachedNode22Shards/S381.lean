import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_5334 : block 5334 = true := by decide +kernel
private theorem block_5335 : block 5335 = true := by decide +kernel
private theorem block_5336 : block 5336 = true := by decide +kernel
private theorem block_5337 : block 5337 = true := by decide +kernel
private theorem block_5338 : block 5338 = true := by decide +kernel
private theorem block_5339 : block 5339 = true := by decide +kernel
private theorem block_5340 : block 5340 = true := by decide +kernel
private theorem block_5341 : block 5341 = true := by decide +kernel
private theorem block_5342 : block 5342 = true := by decide +kernel
private theorem block_5343 : block 5343 = true := by decide +kernel
private theorem block_5344 : block 5344 = true := by decide +kernel
private theorem block_5345 : block 5345 = true := by decide +kernel
private theorem block_5346 : block 5346 = true := by decide +kernel
private theorem block_5347 : block 5347 = true := by decide +kernel

theorem checked_S381 (b : ℕ) (hl : 5334 ≤ b) (hh : b < 5348) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 5334 ∨ b = 5335 ∨ b = 5336 ∨ b = 5337 ∨ b = 5338 ∨ b = 5339 ∨ b = 5340 ∨ b = 5341 ∨ b = 5342 ∨ b = 5343 ∨ b = 5344 ∨ b = 5345 ∨ b = 5346 ∨ b = 5347 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_5334
  · exact block_5335
  · exact block_5336
  · exact block_5337
  · exact block_5338
  · exact block_5339
  · exact block_5340
  · exact block_5341
  · exact block_5342
  · exact block_5343
  · exact block_5344
  · exact block_5345
  · exact block_5346
  · exact block_5347

end BFAsymptotic.ExactNode.CachedNode22
