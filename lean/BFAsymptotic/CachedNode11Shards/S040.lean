import BFAsymptotic.CachedNode11Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode11
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_400 : block 400 = true := by decide +kernel
private theorem block_401 : block 401 = true := by decide +kernel
private theorem block_402 : block 402 = true := by decide +kernel
private theorem block_403 : block 403 = true := by decide +kernel
private theorem block_404 : block 404 = true := by decide +kernel
private theorem block_405 : block 405 = true := by decide +kernel
private theorem block_406 : block 406 = true := by decide +kernel
private theorem block_407 : block 407 = true := by decide +kernel
private theorem block_408 : block 408 = true := by decide +kernel
private theorem block_409 : block 409 = true := by decide +kernel

theorem checked_S040 (b : ℕ) (hl : 400 ≤ b) (hh : b < 410) : b < 1478 → block b = true := by
  intro hfinite
  have h : b = 400 ∨ b = 401 ∨ b = 402 ∨ b = 403 ∨ b = 404 ∨ b = 405 ∨ b = 406 ∨ b = 407 ∨ b = 408 ∨ b = 409 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_400
  · exact block_401
  · exact block_402
  · exact block_403
  · exact block_404
  · exact block_405
  · exact block_406
  · exact block_407
  · exact block_408
  · exact block_409

end BFAsymptotic.ExactNode.CachedNode11
