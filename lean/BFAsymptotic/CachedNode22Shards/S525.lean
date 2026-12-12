import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7350 : block 7350 = true := by decide +kernel
private theorem block_7351 : block 7351 = true := by decide +kernel
private theorem block_7352 : block 7352 = true := by decide +kernel
private theorem block_7353 : block 7353 = true := by decide +kernel
private theorem block_7354 : block 7354 = true := by decide +kernel
private theorem block_7355 : block 7355 = true := by decide +kernel
private theorem block_7356 : block 7356 = true := by decide +kernel
private theorem block_7357 : block 7357 = true := by decide +kernel
private theorem block_7358 : block 7358 = true := by decide +kernel
private theorem block_7359 : block 7359 = true := by decide +kernel
private theorem block_7360 : block 7360 = true := by decide +kernel
private theorem block_7361 : block 7361 = true := by decide +kernel
private theorem block_7362 : block 7362 = true := by decide +kernel
private theorem block_7363 : block 7363 = true := by decide +kernel

theorem checked_S525 (b : ℕ) (hl : 7350 ≤ b) (hh : b < 7364) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7350 ∨ b = 7351 ∨ b = 7352 ∨ b = 7353 ∨ b = 7354 ∨ b = 7355 ∨ b = 7356 ∨ b = 7357 ∨ b = 7358 ∨ b = 7359 ∨ b = 7360 ∨ b = 7361 ∨ b = 7362 ∨ b = 7363 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7350
  · exact block_7351
  · exact block_7352
  · exact block_7353
  · exact block_7354
  · exact block_7355
  · exact block_7356
  · exact block_7357
  · exact block_7358
  · exact block_7359
  · exact block_7360
  · exact block_7361
  · exact block_7362
  · exact block_7363

end BFAsymptotic.ExactNode.CachedNode22
