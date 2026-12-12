import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9310 : block 9310 = true := by decide +kernel
private theorem block_9311 : block 9311 = true := by decide +kernel
private theorem block_9312 : block 9312 = true := by decide +kernel
private theorem block_9313 : block 9313 = true := by decide +kernel
private theorem block_9314 : block 9314 = true := by decide +kernel
private theorem block_9315 : block 9315 = true := by decide +kernel
private theorem block_9316 : block 9316 = true := by decide +kernel
private theorem block_9317 : block 9317 = true := by decide +kernel
private theorem block_9318 : block 9318 = true := by decide +kernel
private theorem block_9319 : block 9319 = true := by decide +kernel
private theorem block_9320 : block 9320 = true := by decide +kernel
private theorem block_9321 : block 9321 = true := by decide +kernel
private theorem block_9322 : block 9322 = true := by decide +kernel
private theorem block_9323 : block 9323 = true := by decide +kernel

theorem checked_S665 (b : ℕ) (hl : 9310 ≤ b) (hh : b < 9324) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9310 ∨ b = 9311 ∨ b = 9312 ∨ b = 9313 ∨ b = 9314 ∨ b = 9315 ∨ b = 9316 ∨ b = 9317 ∨ b = 9318 ∨ b = 9319 ∨ b = 9320 ∨ b = 9321 ∨ b = 9322 ∨ b = 9323 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9310
  · exact block_9311
  · exact block_9312
  · exact block_9313
  · exact block_9314
  · exact block_9315
  · exact block_9316
  · exact block_9317
  · exact block_9318
  · exact block_9319
  · exact block_9320
  · exact block_9321
  · exact block_9322
  · exact block_9323

end BFAsymptotic.ExactNode.CachedNode22
