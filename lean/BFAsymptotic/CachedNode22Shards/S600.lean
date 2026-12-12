import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_8400 : block 8400 = true := by decide +kernel
private theorem block_8401 : block 8401 = true := by decide +kernel
private theorem block_8402 : block 8402 = true := by decide +kernel
private theorem block_8403 : block 8403 = true := by decide +kernel
private theorem block_8404 : block 8404 = true := by decide +kernel
private theorem block_8405 : block 8405 = true := by decide +kernel
private theorem block_8406 : block 8406 = true := by decide +kernel
private theorem block_8407 : block 8407 = true := by decide +kernel
private theorem block_8408 : block 8408 = true := by decide +kernel
private theorem block_8409 : block 8409 = true := by decide +kernel
private theorem block_8410 : block 8410 = true := by decide +kernel
private theorem block_8411 : block 8411 = true := by decide +kernel
private theorem block_8412 : block 8412 = true := by decide +kernel
private theorem block_8413 : block 8413 = true := by decide +kernel

theorem checked_S600 (b : ℕ) (hl : 8400 ≤ b) (hh : b < 8414) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 8400 ∨ b = 8401 ∨ b = 8402 ∨ b = 8403 ∨ b = 8404 ∨ b = 8405 ∨ b = 8406 ∨ b = 8407 ∨ b = 8408 ∨ b = 8409 ∨ b = 8410 ∨ b = 8411 ∨ b = 8412 ∨ b = 8413 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_8400
  · exact block_8401
  · exact block_8402
  · exact block_8403
  · exact block_8404
  · exact block_8405
  · exact block_8406
  · exact block_8407
  · exact block_8408
  · exact block_8409
  · exact block_8410
  · exact block_8411
  · exact block_8412
  · exact block_8413

end BFAsymptotic.ExactNode.CachedNode22
