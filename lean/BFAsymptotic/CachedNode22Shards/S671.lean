import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9394 : block 9394 = true := by decide +kernel
private theorem block_9395 : block 9395 = true := by decide +kernel
private theorem block_9396 : block 9396 = true := by decide +kernel
private theorem block_9397 : block 9397 = true := by decide +kernel
private theorem block_9398 : block 9398 = true := by decide +kernel
private theorem block_9399 : block 9399 = true := by decide +kernel
private theorem block_9400 : block 9400 = true := by decide +kernel
private theorem block_9401 : block 9401 = true := by decide +kernel
private theorem block_9402 : block 9402 = true := by decide +kernel
private theorem block_9403 : block 9403 = true := by decide +kernel
private theorem block_9404 : block 9404 = true := by decide +kernel
private theorem block_9405 : block 9405 = true := by decide +kernel
private theorem block_9406 : block 9406 = true := by decide +kernel
private theorem block_9407 : block 9407 = true := by decide +kernel

theorem checked_S671 (b : ℕ) (hl : 9394 ≤ b) (hh : b < 9408) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9394 ∨ b = 9395 ∨ b = 9396 ∨ b = 9397 ∨ b = 9398 ∨ b = 9399 ∨ b = 9400 ∨ b = 9401 ∨ b = 9402 ∨ b = 9403 ∨ b = 9404 ∨ b = 9405 ∨ b = 9406 ∨ b = 9407 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9394
  · exact block_9395
  · exact block_9396
  · exact block_9397
  · exact block_9398
  · exact block_9399
  · exact block_9400
  · exact block_9401
  · exact block_9402
  · exact block_9403
  · exact block_9404
  · exact block_9405
  · exact block_9406
  · exact block_9407

end BFAsymptotic.ExactNode.CachedNode22
