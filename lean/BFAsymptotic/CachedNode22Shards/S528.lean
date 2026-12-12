import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_7392 : block 7392 = true := by decide +kernel
private theorem block_7393 : block 7393 = true := by decide +kernel
private theorem block_7394 : block 7394 = true := by decide +kernel
private theorem block_7395 : block 7395 = true := by decide +kernel
private theorem block_7396 : block 7396 = true := by decide +kernel
private theorem block_7397 : block 7397 = true := by decide +kernel
private theorem block_7398 : block 7398 = true := by decide +kernel
private theorem block_7399 : block 7399 = true := by decide +kernel
private theorem block_7400 : block 7400 = true := by decide +kernel
private theorem block_7401 : block 7401 = true := by decide +kernel
private theorem block_7402 : block 7402 = true := by decide +kernel
private theorem block_7403 : block 7403 = true := by decide +kernel
private theorem block_7404 : block 7404 = true := by decide +kernel
private theorem block_7405 : block 7405 = true := by decide +kernel

theorem checked_S528 (b : ℕ) (hl : 7392 ≤ b) (hh : b < 7406) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 7392 ∨ b = 7393 ∨ b = 7394 ∨ b = 7395 ∨ b = 7396 ∨ b = 7397 ∨ b = 7398 ∨ b = 7399 ∨ b = 7400 ∨ b = 7401 ∨ b = 7402 ∨ b = 7403 ∨ b = 7404 ∨ b = 7405 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_7392
  · exact block_7393
  · exact block_7394
  · exact block_7395
  · exact block_7396
  · exact block_7397
  · exact block_7398
  · exact block_7399
  · exact block_7400
  · exact block_7401
  · exact block_7402
  · exact block_7403
  · exact block_7404
  · exact block_7405

end BFAsymptotic.ExactNode.CachedNode22
