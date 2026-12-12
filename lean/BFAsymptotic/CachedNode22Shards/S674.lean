import BFAsymptotic.CachedNode22Shards.Base

namespace BFAsymptotic.ExactNode.CachedNode22
open TierKey Bellman

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private theorem block_9436 : block 9436 = true := by decide +kernel
private theorem block_9437 : block 9437 = true := by decide +kernel
private theorem block_9438 : block 9438 = true := by decide +kernel
private theorem block_9439 : block 9439 = true := by decide +kernel
private theorem block_9440 : block 9440 = true := by decide +kernel
private theorem block_9441 : block 9441 = true := by decide +kernel
private theorem block_9442 : block 9442 = true := by decide +kernel
private theorem block_9443 : block 9443 = true := by decide +kernel
private theorem block_9444 : block 9444 = true := by decide +kernel
private theorem block_9445 : block 9445 = true := by decide +kernel
private theorem block_9446 : block 9446 = true := by decide +kernel
private theorem block_9447 : block 9447 = true := by decide +kernel
private theorem block_9448 : block 9448 = true := by decide +kernel
private theorem block_9449 : block 9449 = true := by decide +kernel

theorem checked_S674 (b : ℕ) (hl : 9436 ≤ b) (hh : b < 9450) : b < 11408 → block b = true := by
  intro hfinite
  have h : b = 9436 ∨ b = 9437 ∨ b = 9438 ∨ b = 9439 ∨ b = 9440 ∨ b = 9441 ∨ b = 9442 ∨ b = 9443 ∨ b = 9444 ∨ b = 9445 ∨ b = 9446 ∨ b = 9447 ∨ b = 9448 ∨ b = 9449 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block_9436
  · exact block_9437
  · exact block_9438
  · exact block_9439
  · exact block_9440
  · exact block_9441
  · exact block_9442
  · exact block_9443
  · exact block_9444
  · exact block_9445
  · exact block_9446
  · exact block_9447
  · exact block_9448
  · exact block_9449

end BFAsymptotic.ExactNode.CachedNode22
